<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# BANKRUPTCY.md — Architectural Reset & New Dense Core Specification

**Declared:** 2026-12-10
**Repository:** `bjornpagen/idris-llvm` (clean-slate orphan reset replacing the deleted `bjornpagen/idris-llvm` repo at `afbd3aa26`)
**Supersedes:** `proposals/0000`–`0028`, `AM_I_BEING_A_GOOD_ORCHESTRATOR.md`, `tools/lanes/`, and the MLIR/ODS sections of `AGENTS.md`.

This document is the binding design specification for the clean-slate rebuild of this compiler. Nothing is implemented outside these boundaries, and no future agent or contributor may re-introduce any deleted mechanism without deleting something larger first.

---

## 1. Why We Declared Bankruptcy

At `afbd3aa26`, the repository reached **~584,000 lines of code and specs**:

- `compiler/src/` (89.1k LOC Idris), `compiler/checker/` (73.1k LOC), `compiler/spec/` (48.5k LOC)
- `core/` (209.3k LOC C++/TableGen/generated headers across 778 files)
- `upstream/` (**117 active `.patch` files = 40,287 lines**; 126 patches / 44.3k lines including staged diffs)
- `proposals/` (29 proposals, 28.9k lines), `harness/` (18.6k LOC), `tools/` (7.4k LOC incl. 3.4k LOC in `tools/lanes/`)
- **Actual outcome on disk:**
  - `build/dev` does **not compile** (`Restater.cpp:177` `TypeID::get` ambiguity).
  - Rung 0 (`hello`, `3SUM`, `leet-*`): **0 / 10 passing**.
  - Rung 1 (`make test` sample): **1 / 93 passing**.
  - Self-hosting (`make self`): **never completed Stage 1 end-to-end**.
  - Linux targets built: **0 of 3**. Benchmark records: **none**. Stack sizes in `CMakeLists.txt`: **unmeasured on all 4 targets**.

### Root Causes (Diagnosed Against the Code)
1. **MLIR was a catastrophic negative-ROI dependency.** **76 of 117 active upstream patches (36,002 lines — 89.4% of the patch quilt)** patched MLIR itself (iterative walks/parsers, unmerged Early Exits PR #166688, unmerged One-Shot Bufferize PRs, custom ODS typed variadics/builders, DataFlow fixes, 9.7k-line TOSA compliance tables we don't even use). Meanwhile, our passes barely used `DialectConversion` or `GreedyPatternRewriteDriver` (disabling folding and region simplification when they did). By contrast, **LLVM core needed only 7 patches (684 lines)**.
2. **242 ops, 60 interfaces, 118 generated files, and C++26 template proof theater.** Splitting every leaf runtime call into its own ODS op (`48 io.*`, `25 array.*`, `20 big.*`, `19 str.*`, etc.) and compiling 84 type-inference rules into a De Bruijn-indexed C++ template AST interpreter (`Kernel.h`, `Parts.h.inc`, `StageLicense`, `EffectRewrite`, 23-type closed `OneOf` ladders) exploded spec+IR to **158.5k LOC**, triggered a Clang compiler bug (`upstream/176`), and still left `hello` crashing.
3. **Mutable optimization facts stuffed into MLIR's immutable SSA `Type` system.** Encoding 13 `Hold` states × 2 `Uses` × 6 `GradeClass`es + constructor refinements + staticness inside `!idr.*` types turned every optimization into a cascading type-repair problem (`Restate.cpp` 1.1k, `OpsCast.cpp` 1.5k, `Specialize/Open.cpp` 1.1k, `Lifetimes/Lend.cpp` 564, `Slots.cpp` 360).
4. **35,000 lines of certified-termination proof theater in `compiler/src/` that still checked at runtime.** `Proof/*` (5.7k), `Frontend/Growth/*` (17.7k), `Core/Normalise/Run.idr` (1.9k), and `Translate/` proof plumbing existed to ban `assert_total`, yet `Finite.idr` *still* dynamically checked every request against the bounds at runtime and kept $O(N^2)$ proof-chain scans.
5. **Process sprawl.** A 3.4k-LOC single-checkout JSON hunk-recorder (`tools/lanes/`), an 18.6k-LOC bespoke lit/fuzzer/objdump harness (`harness/`), and 29 unbuilt proposals piled 11 speculative cutovers ahead of compiling `hello world`.

---

## 2. The Non-Negotiable Product Contract (Unchanged)

Applying the Elon Algorithm: we **keep** every real user, language, safety, and systems requirement pinned in this repository, and **delete** every implementation dogma that got in its way.

1. **Strict monomorphic subset of Idris 2, never a contradiction.** Every flag, pragma, and default (`partial`, `covering`, `total`, `%default`, `--total`) means what upstream Idris 2 means. Eager evaluation is the meaning: unused computations' crashes and non-termination happen unless the derived effect row rules them out.
2. **Zero erasure & zero uniform boxing.** Quantity 0 has no runtime value; quantity 1 (`once`) is checked and exploited. Constructs with whole-program-bounded choices compile via specialization, closed sums, and defunctionalization. Truly megamorphic constructs are refused with a structured 4-field `unsupported` error (`what`, `where`, `why` rule enum, `guidance`) decided by total analyses — never by optimizer luck, never silently boxed.
3. **Counted, frame-limited, acyclic memory — no GC.** Perceus-style exact reference counting with borrowing, FBIP in-place reuse, static `.rodata` constants, stack/arena escape, intrusive O(1)-stack typed drops, and `knots` cycle refusal. Linear `in_place` promises honoured or refused (`unsupported (uniqueness)`).
4. **Proper tail calls, TRMC, and small statically-bounded native stacks.** Tail calls (`musttail`/`tailcc`) never grow the stack; TRMC self-calls lower to destination loops; non-tail cycles use headerless, linkless contiguous heap frame stacks. Acyclic native stack depth is computed at build time from LLVM codegen frame sizes (`DiagnosticInfoStackSize`) and guarded by stack-clash probes + guard pages.
5. **Four first-class targets, strict hosts, static linking.** `aarch64-apple-darwin` (16 KiB), `aarch64-linux-gnu` (16 KiB), `aarch64-linux-gnu` (4 KiB), `x86_64-linux-gnu` (4 KiB). Single target table; zero per-target branches elsewhere. Link OS libc (`libSystem` / `glibc`) dynamically, everything else statically (PIE). Starts under `overcommit_memory=2` and `ulimit -v`, commits nothing before use. Exact Unix exit statuses (`0`, `exit n`, `1` crash, `111` OOM, `126` unsupported CPU/page, `SIGABRT` internal error).
6. **Single-meaning primitives.** Every runtime primitive (strings, bigints, IO, buffers) has one meaning in `runtime/`, called by compile-time folders. Inline arithmetic (Euclidean div/mod, total shifts, char conversions) has one C++ numeric-domain template instantiated as folder, interval transfer, and LLVM IR lowering.
7. **Two hosts & self-hosting.** All our Idris (`compiler/checker`, `compiler/front`, `libs/`) compiles under both stock Idris 2 on Chez and our own compiler, reaching a byte-identical `stage 2 == stage 3` self-host (`make self`).
8. **Future-proofed for Sync/Async Rust (`0027`), Thread-per-Core Shards (`0017`), and ML/Array Kernels (`0019` + 10-411).** Rust is the one canonical drop-down language (never Go, never raw C FFI, never Tokio, never Rust calling back into Idris). Direct **LLVM IR** is the one lowering target (retaining CPU SIMD + NVPTX/AMDGPU + trivial Metal text rendering later).

---

## 3. The Engineering Laws (Elon Algorithm + Geohot 10-411)

1. **No MLIR, no TableGen, no ODS, no `specgen`.** The entire backend is plain, readable, idiomatic C++23/26 over our own hash-consed `UOp` IR emitting LLVM IR directly via `llvm::IRBuilder`.
2. **Hard LOC ceiling.** The entire new compiler core (`compiler/front/` + `core/`, excluding `compiler/checker/` and `runtime/`) MUST stay **under 20,000 LOC** (target ~15,000 LOC). If a subsystem exceeds its LOC budget, stop and fix the representation before adding features.
3. **Always green, vertical-slice rungs.** Every rung compiles cleanly in seconds and passes **100%** of its gate tests before the next rung starts. Never commit unbuilt code to `main`. Never start a refactoring cutover while `hello` is red.
4. **No C++ template-AST proof theater.** Plain `switch`es over closed enums, small structs, flat integer-indexed vectors (`std::vector` / arenas). No De Bruijn template interpreters (`Kernel.h`), no per-op `Parts` wrapper structs, no `StageLicense` passkeys, no 23-type `OneOf` ladders. Keep LLVM/C++ assertions ON everywhere.
5. **No certified-termination proof towers that still check at runtime.** Use clean, total structural checks (e.g. homeomorphic embedding / cycle detection on instantiation stacks) instead of 35k lines of erased `Accessible` proofs.
6. **Standard git, no `tools/lanes/` hunk surgery.** Disjoint file ownership per lane or standard git branches/worktrees. Every lane builds and tests before merging.
7. **Every optimization has a measurement.** Delete before optimizing. No pass survives unless it pays its LOC budget on real programs or benchmarks.

---

## 4. The New Dense Core Architecture

```text
Idris 2 Source (.idr)
  │
  ▼  compiler/checker/ (~58k LOC trimmed Idris 2 QTT checker — no Run.idr proof tax)
  ▼  compiler/front/   (~4k LOC Idris — Profile, simple Mono/Growth, TT -> .uir)
  │  compact .uir (binary + human-readable text format)
  ▼
core/ (~11k–13k LOC C++ — ZERO MLIR, ZERO TableGen, ZERO specgen)
  ├── UOp.{h,cpp}      (~800 L)  Hash-consed arena UOp(op, ty, flags, src[], arg),
  │                              ~38 closed ops, .uir text/binary codec, O(N) verifier
  ├── Props.{h,cpp}    (~800 L)  Memoized recursive properties: bounds [lo,hi], effects,
  │                              shape, has_effectful_drop, is_send, DBM zones, uses
  ├── Rewrite.{h,cpp}  (~600 L)  Bottom-up greedy PatternMatcher + graph_rewrite +
  │                              runtime-backed folding + SCCP + reachability DCE
  ├── Layout.{h,cpp}   (~900 L)  ADT SumLayout (Single|Tagged|Niched Rules A&B),
  │                              byte-class numerals, thin-cycle boxing, DMP cell order
  ├── Defunc.cpp       (~700 L)  Lambda-lift + closed-sum defunc + knots + send check
  ├── Opt.cpp        (~1,000 L)  Inlining, specialization, contification, bounds narrowing,
  │                              concat/builder/writer fusion (0006)
  ├── Arrays.cpp     (~1,200 L)  10-411 Rangeify + movement ops + fusion + LArray
  │                              move algebra (read/exchange/update/swap + F1–F4)
  ├── Memory.cpp     (~1,500 L)  4-layer redesigned memory model (Borrow + Perceus +
  │                              Uniqueness/FBIP Reuse + Escape/Static)
  ├── Tail.cpp       (~1,000 L)  TRMC destination loops + constant-free LIFO frame stacks
  ├── EmitLLVM.cpp   (~2,000 L)  Direct UOp -> llvm::IRBuilder (tailcc, musttail,
  │                              SCC typed drops, !invariant.group + launder, coro seam)
  └── Driver/Target  (~2,800 L)  SALVAGED LLVM driver (bitcode prep/link, O3, post-O3
                                 InlineAllocator, XXH3-128 SCC bins, stack bounds)
  │
  ▼  Linked statically with salvaged runtime/ (9.6k LOC) + libs/ (2.2k LOC)
Native PIE Executable (arm64-darwin, arm64-linux 4K/16K, x86_64-linux)
```

### 4.1 The Closed Scoped-Region UOp IR (45 Ops, Hard Cap ≤ 45)

Formalized, proved, and oracle-tested first in `compiler/uop/` (Idris 2, `%default total`, zero `believe_me`, zero `assert_total`, zero holes) before mirroring 1-for-1 in C++ (`core/UOp.{h,cpp}`).

**Graph topology (Scoped-Region Flat Arena — Cranelift aegraph + Lean 4 LCNF join points + flat UOp arena):**
- Each `Function` owns flat dense arenas: `nodes: vector<UOp>` (`UOpId = uint32_t`, every `UOp` produces 0 or 1 value), `srcs: vector<UOpId>`, `regions: vector<Region>` (`RegionId = uint32_t`).
- `Region { parent: RegionId, kind: RegionKind, params: Slice<UOpId>, stmts: Slice<UOpId>, term: UOpId }`:
  - `parent` defines the strict rooted lexical nesting tree (O(1) dominance).
  - `params[]` are distinct `PARAM` `UOpId`s with `home == self` (cross-region scope collision is impossible).
  - `stmts[]` is the exact eager execution spine for all effectful, allocating, mutable, RC, control-binding, and heap-reading (`FIELD`/`TAG`/`ARRAY_INDEX`) UOps — eliminating Sea-of-Nodes `AFTER` chains and Tinygrad `END` ops completely.
  - `term` is the sole region terminator (`RETURN | JUMP | SWITCH | TAIL_CALL | WAIT | CRASH | UNREACHABLE`) — statements or caller `DROP`s after `TAIL_CALL` are unrepresentable.
- `UOp { op: Op (uint8_t), subop: uint8_t, flags: uint16_t, ty: TypeId, home: RegionId, src: Slice<UOpId>, arg: ArgId }`.

**Scoped hash-cons & memory-barrier law (non-negotiable, machine-checked in `UOp.Proofs`):**
- **Zero dual-role ops:** `opCanHashCons o == (opRole o == RolePure)`. Only pure, total, non-allocating, non-mutable-writing nodes enter the dominator/nesting-tree `ScopedHashMap` (pushed on `Region` entry, popped on exit): `CONST` (IEEE-754 floats keyed by raw `Bits64`, never `Double ==`!), `ALU` (div/mod take a `GUARD(NonZero)` witness), `CAST` (`CastTyping` statically forbids forging `TReuseTok`/`THolePtr`/`TSum`/`TLArray`), `WHERE`, `FIELD` (100% pure!), `TAG`, `ARRAY_INDEX`, `ARRAY_VIEW`, and `EXT_CALL` with `effects == 0 && memory(none) && !allocates && !writes_rc && !is_fork`.
- **Heap-read causal anchoring & barrier eviction:** `FIELD`, `TAG`, and `ARRAY_INDEX` still CSE within a memory-quiescent span, but freshly allocated heap-read nodes are anchored causally in `stmts[]` and evicted from `ScopedTable` on any cell-destroying or memory-mutating barrier (`RESET`, `REUSE`, `DROP`, `STORE`, `EXCHANGE`, `SWAP`, `ARRAY_UPDATE`, `HOLE(Fill)`, `MEMO_FORCE`, `CALL`, `APPLY`, writing `EXT_CALL`) so a field load can never sink past or alias across in-place reuse or mutation (`evictHeapReadsClearsHeapKeys`).
- **NEVER hash-cons `CON` or any allocating / effectful / mutable / RC / capability / control node!** 0-word atoms (`Nil`, `Nothing`, `True`, `Zero`) are `CONST` (consed); field-bearing `CON` is an allocation in `stmts[]` so hash-consing never creates spurious sharing (`rc == 2`) that breaks FBIP reuse or uniqueness. Immutable `.rodata` dedup happens only in `Memory.cpp` Step 4 gated on `covered_promise(T) == false`.
- **Unforgeable linear capabilities:**
  - `TReuseTok` is minted **exclusively** by `RESET` (consuming an `Owned` cell: `rc == 1` → `Token(cell)` with 0 allocs; `rc >= 2` → decrements `rc` + `NullToken`) or `CONST(NullToken)`. `CAST` can never fabricate `TReuseTok`.
  - TRMC holes live exclusively under `HOLE` (`Root | Field idx | Fill | Take`) and `CON`'s `holeMask` — there is no `CHole` constant, no `FieldHoleAddr` mode on `FIELD`, and no dummy `idx = 0` on `LOAD`/`STORE`.
- **Parse, don't validate on `GUARD`:** `GUARD` lives in `stmts[]` and returns a witnessed `UOpId` (0 runtime cost in `EmitLLVM`). Downstream guarded ops take that witnessed `UOpId`, making hoisting past `GUARD` impossible by data-dependence while still permitting scoped CSE underneath `GUARD`.

**Hard refusals (never add these ops or IR seams):**
- No `CUSTOM`/`CUSTOMI`/`INS`/`PROGRAM`/`LINEAR` — lower through `EXT_CALL` + `EmitLLVM`.
- No `VECTORIZE` / `GEP` / `STACK` / `AFTER` / `END` first-class ops.
- No `FORK` opcode — shard `FORK` is an `EXT_CALL` carrying `ExtFlag::IsFork` (checked by post-defunc `unsupported (send)` and non-borrowing in `Memory.cpp`); async scheduling uses `WAIT`.
- No e-graph / `eclass` / equality-saturation primitives in the IR, no MimIR open axiom plugins, no `ALLREDUCE`/`UNSHARD`/`DETACH` before self-host, and no unbounded fixpoint rewrite governors (use terminating normal-form rules + fixed pass order / bottom-up SCC waves).

**The complete closed 45-op set (machine-checked `length allOps = 45 ≤ 45`, `NoDup allOps` in `compiler/uop/`):**

1. **Values & Scalar Pure (5 ops):**
   - `CONST` (unit, bool, exact fixed-width `CBits`, IEEE-754 `Bits64` `CF64`, char, `Big`, UTF-8 string, 0-word atom, `EmptyBuilder`, `NullToken` — NO `CHole`)
   - `PARAM` (`home: RegionId`, `slot`, `Borrow | Owned | Unique`)
   - `ALU` (`subop: AluOp` — 51 unary/binary scalar ops with exact `UOp.Bits` semantics matching `runtime/Numeric/Inline.h`: wrapping two's-complement, Euclidean div/mod with `INT_MIN / -1` wrap, total bidirectional shifts, Unicode scalar `ToCharS/U`, `MinusLeadsS/F`)
   - `CAST` (`subop: CastOp` — `ZExt | SExt | Trunc | SIToFP | UIToFP | FPToSI | FPToUI | Bitcast | NumWiden | NumNarrow`; `CastTyping` statically forbids forging `TReuseTok`/`THolePtr`/`TSum`/`TLArray`)
   - `WHERE` (total branchless ternary select)
2. **Structured Regions, Control & Guards (11 ops):**
   - `JOIN` (strictly acyclic local continuation with ownership-typed params; back-edges unrepresentable), `LOOP` (cyclic structured tail-loop with ownership-typed params — ONLY valid back-edge target), `JUMP`
   - `SWITCH` (int/bool/char multi-way branch; `Double` literal matches lower to `ALU(FEq)` + bool `SWITCH` in `compiler/front/` per `0023` F1)
   - `RETURN` (value-exit terminator for `FnBody`, `LAMBDA`, `MEMO_DELAY`, `ARRAY_BUILD`, `RANGE`, `REDUCE`, `ARRAY_UPDATE`)
   - `CALL` (direct non-tail call), `TAIL_CALL` (`musttail call tailcc`; forbids caller `DROP`s after)
   - `GUARD` (`subop: GuardKind` = `NonZero | InBounds | InRange | NonEmpty | Finite | FitsByte | HoldsString | DistinctBuf` + `CrashCause` + `LocId`, returning witnessed `UOpId`)
   - `CRASH` (typed `CrashCause` + `LocId` + optional msg/operand), `UNREACHABLE` (`effects == 0`, valid ONLY from `TrustedTotal` erased proof or dead branch)
   - `WAIT` *(reserved Day 1 for `0017`/Async Rust: 2-branch terminator `resume(val)` / `cancel`, lowers to `llvm.coro.*` + `musttail`)*
3. **ADTs, Closures & Suspensions (7 ops):**
   - `CON` (`sumId`, `ctorId`, `holeMask`, initialized `fields[]` — NEVER hash-consed; bits set in `holeMask` allocate TRMC destination holes directly)
   - `FIELD` (100% pure immutable ADT field projection), `TAG` (pure sum tag)
   - `LAMBDA`, `APPLY` *(eliminated first by `Defunc.cpp` into `CON`/`SWITCH`)*
   - `MEMO_DELAY` (lazy cell / per-shard `Static i` CAF), `MEMO_FORCE` (`subop: MemoMode` = `Shared | Consume` per `0004`)
4. **Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Text (14 ops):**
   - **High-level pull-arrays (eliminated by `Arrays.cpp` before `Memory.cpp`):** `ARRAY_BUILD` (rank-indexed `Vect` extents + body region; replaces all 6 Tinygrad movement ops with zero-length safety), `ARRAY_INDEX` (pure on immutable `Array` & strided `ARRAY_VIEW`), `ARRAY_VIEW` (O(1) zero-copy strided LMAD subview matching `idris_rt_memref`)
   - **Rangeify loops & kernels:** `RANGE` (structured counted loop region with `extent_uop` + `AxisKind = Loop|Unroll|Upcast|Thread|Global|Local`; 0 iters on `extent == 0`, eliminates `END`), `REDUCE` (proved AC reductions only; strict float folds remain `LOOP`), `BARRIER`
   - **First-class linear / mutable memory (`LArray`, `IORef`, `IOArray`, `Data.Buffer`, arenas):** `ALLOC` (dynamic `count_uop`, `AllocKind = HeapUncounted|HeapObject|Buffer|IORef|IOArray|Arena|Local`), `LOAD` (`Borrow | MaybeCell | UnalignedBytes` on typed `BufTarget`), `STORE` (`Raw | UnalignedBytes` on typed `BufTarget`), `EXCHANGE` (slot ↔ SSA value, zero hidden release), `SWAP` (slot ↔ slot, total on `i == k`, 0 RC, 0 flow), `ARRAY_UPDATE` (atomic in-place region where `buf` is unnameable and `old` keeps `rc == 1`)
   - **Text (`0006`):** `STR_CONCAT` (variadic typed pieces, fuses with `putStr` to `idris_rt_io_put_*`), `STR_WRITE` (variadic 4-word linear `Builder` append; `EmptyBuilder` is `CONST`, freeze is `EXT_CALL(idris_rt_str_freeze)`)
5. **Memory, Perceus RC, FBIP Reuse, TRMC Holes & Frame Stack (7 ops):**
   - `DUP`, `DROP` (`subop: DropKind` = `Full | UniqueDeep | Unshare | Token | MaybeToken`; carries `IO` iff `has_effectful_drop(ty)`), `IS_UNIQUE` (ordered `stmts[]` `bool` query for copy-on-write arrays/buffers), `RESET` (sole unforgeable `TReuseTok` mint: consumes `Owned` cell, yields `Token(cell)` on `rc == 1` or decrements + `NullToken` on `rc >= 2`), `REUSE` (recycles `TReuseTok` skipping unchanged fields + mandatory `launder.invariant.group`), `HOLE` (`Root | Field idx | Fill | Take` — linear write-once TRMC destination capability), `FRAME_OP` (`Push | Top | Pop | FieldLoad | FieldStore` on headerless linkless LIFO frame stack)
6. **Unified Runtime & Foreign Call (1 op — replaces 105+ leaf runtime/foreign ops):**
   - `EXT_CALL(ExtSymId, args...)`
   - One static `ExtSym` table defines every `runtime/` leaf C function, future Rust shims (`0027`), `idris_rt_arena_*`, `idris_rt_str_freeze`, and future shard `FORK` (`ExtFlag::IsFork`): symbol, signature, 5-bit effect mask, per-arg ownership mode (`Borrow | Owned | Unique`), LLVM attrs (`memory(...)`, `allocsize`, `allockind`, `noreturn`, `cold`, `nocallback`), and flags (`IsFork`, `IsAllocatorHelper`, `Foldable`, `WritesRc`).

**`.uir` Interchange Format:** Both a canonical compact LEB128 binary wire format (`UIR\x01`, `UOp.Wire` with universal machine-checked `wireFnRoundtrip` in `UOp.WireProofs`) and a lossless human-readable ASCII `.uir` printer (`UOp.Codec`) formalized in `compiler/uop/`.

---

### 4.2 Pure Structural Properties (`Props.{h,cpp}`) vs Flow-Sensitive Analyses

Mutable optimization facts are **NEVER baked into immutable IR types**. `Props` memoizes only truly flow-insensitive/structural facts in dense flat `std::vector`s:

- `ty(u)` — plain monomorphic value/ADT/array/`HolePtr`/`ReuseToken`/foreign `TypeId` (NO `Hold` / `Unique` / `Static` / `Refined` states inside `TypeId`).
- `shape(u)` — rank + symbolic/constant extent tuple for arrays.
- `interval(u)` — flow-insensitive integer interval `[lo, hi]`.
- `op_effects(u)` — local **5-bit mask**: `IO | CRASH | DIVERGE | EXIT | WAIT` (`WAIT` reserved Day 1). Interprocedural `fn_effects` is computed by a call-graph SCC fixpoint.
- `has_effectful_drop(T)`, `is_send(T)`, `covered_promise(T)` — inductive over the closed type DAG.
- `cost(u)` — cost model for inlining/rematerialization.

Separately (never stuffed into shared `UOpId` memo slots):
- **Flow-sensitive Miné DBM zones (`0001` Stage 2):** computed in `Opt.cpp`'s single forward scoped region walk seeded from S1-trusted erased proofs and `SWITCH`/`GUARD` constraints (widening at `LOOP` headers MUST NOT close its left operand per Miné Thm 7).
- **`uses(u)`:** computed reverse use-count array (`std::vector<uint32_t>`).

---

### 4.3 One Rewrite Engine (`Rewrite.{h,cpp}`)

Terminating normal-form `PatternMatcher` driven by a fixed pass sequence + bottom-up call-graph SCC waves (MLton/Mojo model — **zero** unbounded fixpoint rewrite governors) + Wegman-Zadeck per-function SCCP:
- **Constant folding** calls `runtime/` natively (strings, bigs, floats with `-ffp-contract=off` and `-disable-fp-call-folding` — single meaning, zero host-libm drift) and our single-source C++ numeric-domain templates.
- **Bounds & proof-driven simplification (`0001`, `0025`):**
  - **S1 Erased-Premise Soundness Gate (mandatory Day 1):** An erased quantity-0 proof (`LT`, `LTE`, `Fin`, `Equal`, `Void`, `Accessible`) is trusted **only** if its transitive `refersTo` closure reaches exclusively `IsTerminating`, `IsCovering`, strictly-positive, `assert_total`/`believe_me`/hole-free, non-`Inf`-guarded definitions. Unproved erased premises are **never refused** — they simply state nothing (`GUARD(in_bounds)` stays; `impossible` emits `CRASH(PremiseFalse)`, not `UNREACHABLE`; `mustprogress` is withheld).
  - Trusted proofs feed constructor-derived **DBM zones** (`x - y <= c`, derived generically from inductive constructor equations — never recognizing `LTE`/`Fin` by name) in `Opt.cpp`'s forward scoped walk, deleting proved `GUARD`s, narrowing `Nat`/`Big` loop indices to machine words, and folding impossible `SWITCH` arms.
- **Reachability DCE** is trivial: unreachable pure nodes disappear automatically during arena compaction.
- **Deterministic naming (`0018`):** All content digests use **XXH3-128** (`__idr.<low64>`), locations stripped from all keys and never reaching emitted bytes.

---

### 4.4 Data & Cell Layout Engine (`Layout.{h,cpp}`)

One single layout specification shared by all passes and LLVM lowering (`0024`, `0025`, `0026`, `0021`):
- **Raw untagged pointers everywhere (`0024` D1):** No pointer tagging, no NaN boxing, no compression; preserves Apple Silicon DMP (4 GiB-aligned heap span + frame chunks + native stack at span start).
- **Cell layout (`0024` D2, `0008` S3):** `idris_rt_header { uint32_t count; uint32_t info; }` (8 bytes, `info` = tag alone, no `objs`/`kind`) → **all counted/object slots first** → uncounted scalar fields (most-aligned first). **Never pad cells to 64 bytes.** Atoms (constructors with **0 runtime words**) are never heap-allocated (`0010`).
- **Byte-class numerals ONLY (`0025` D2):** Closed-height numeral families (`Fin n`, `Elem`, user Peano types — derived generically from index equations) lower strictly to `i8` (`≤ 2^8`), `i16` (`≤ 2^16`), `i32` (`≤ 2^32`), `i64` (`≤ 2^64`), or `Big` (`> 2^64`). **Never emit irregular `i7`/`i15` storage types** (they break LLVM `LoopVectorize`/`SLPVectorizer` and emit extra masks). Functions polymorphic in numeral height specialize on the finite 5-class set (`u8/u16/u32/u64/big`).
- **Niche sums from Day 1 (`0026`):** `Component { Type, bool counted, Niche { int64_t first; uint64_t count; } }` and `SumLayout = std::variant<Single, Tagged{IntTy}, Niched{slot, untagged, first}>`.
  - Niches: cell ref `[0, 2)` (`NULL` & `1`), `Big`/`Nat` `[0, 1)` (`0`), sum tag `[n, 2^w)`, recursive slot intersection.
  - Rules A (single payload ctor) & B (multi-payload Rust-2022 style) + N3 thin-cycle boxing (`Maybe Term` stays unboxed!).
  - Verified by `static_assert` against ONE shared count-free predicate in `runtime/idris_rt.h` so RC touches zero tag dispatch on niched sums.
  - LLVM `!range` metadata derived directly from niche complement.
- **Orthogonal layout wrapper (`0021` D1):** ADT declarations stay decoupled from representation (`Cell | InPlace | Packed | Columnar`) so arrays of records/sums split cleanly into SoA columns (`0019`/`0021`), and future exclusive preorder packed buffers (`0021`) slot in between exclusivity and RC commit without changing the IR.

---

### 4.5 The Redesigned 4-Layer Memory Management Model (`Memory.cpp`)

Replaces `Grades`, `Restate`, `OpsCast`, `Slots`, `Lifetimes`, `Ownership`, `InPlace`, `Counting/*`, and `Lend.cpp` (~18k+ LOC) with **one unified ~1,500-LOC `Memory.cpp` pass** over the clean UOp DAG:

#### Layer 1 — Static Type Properties (Computed Once)
- `Repr`: `Scalar` (unboxed, 0 RC) | `Cell` (8-byte header: `rc == 0` immortal static or scoped stack/arena, `rc == 1` unique/exclusive, `rc >= 2` shared, `rc == UINT32_MAX` saturated; single check `rc - 1 < UINT32_MAX - 1`) | `Foreign(Rust T)` (0 Idris object slots, static `rust_drop_T`, optional borrow/pin state word; constants/immutable statics carry NO borrow state).
- `has_effectful_drop(T)` and `is_send(T)` (see §4.2).

#### Layer 2 — Grade-Free Pre-RC IR & Explicit Resource Transitions
- **No RC ops, no `grade.cast` anywhere before `Memory.cpp`.** Quantity `1` (`Linear`) is a 1-bit flag on binders/params verified on every path.
- **First-class linear `LArray` + complete pre-RC move algebra (`0007`, `0028`):**
  - `LArray` is a direct linear buffer handle (never wrapped in an open/close/rebuilt cell per op).
  - Pre-RC array ops leave **zero uninitialized slot holes**: `ARRAY_READ` (borrow), `ARRAY_EXCHANGE` (slot ↔ SSA value, NO hidden lowering release!), `ARRAY_UPDATE` (atomic in-place region), and **`ARRAY_SWAP`** (slot ↔ slot, total on `i == k`, 0 RC, 0 flow).
  - One O(N) scoped forward walk (dense memory-class IDs + undo log across once-executed branches) runs F1–F4 before `Memory.cpp`, collapsing read+exchange pairs into `ARRAY_SWAP` so `three-sum`'s `sift` emits **0 RC ops and 0 reloads per swap**.
- **Consuming force (`0004`):** `MEMO_CONSUME` vs `MEMO_RUN` breaks the `(>>)` IO sharing circle; `Forced` and by-name memo states are immutable.

#### Layer 3 — The 4-Step `Memory.cpp` Pass (Linear Time, Zero Type-Mutation Cascades)
1. **Interprocedural Borrow Inference (`0002`, Counting Immutable Beans, Perceus):**
   - Conventions per param: `Owned` (caller transfers +1) or `Borrowed` (caller keeps owner alive; callee pays +0, `DUP`s only a projected part it stores/returns — never forcing the whole view parameter owned).
   - **Owner-chain liveness (`0002` S1):** Single backward `LiveAfter` walk per function; lend an argument whenever *any ancestor on its part-of chain* is live after the site. Never lend a dead dynamically-sized structure (preserves frame-limited space bound), **never lend when doing so would place a caller-side `DROP` after a `TAIL_CALL`** (preserves `musttail`), and **never lend a value or ancestor feeding `REUSE`**.
   - **Per-call-site specialization (`0002` S3):** Clone up to 3 convention versions per callee (bounded fallback to `Owned`).
   - **Two-axis safety:** Distinguish `Borrowed` (counted memory held by owner — legal to `DUP` a part) from `Scoped` (arena/stack memory — `DUP` forbidden by construction).
   - **Async/Wait & Rust FFI rules (locked Day 1):** A `Borrowed` param cannot survive across a `WAIT` unless its owner is pinned in the same coroutine frame; nothing is `Borrowed` across `FORK`. For `EXT_CALL`: `Borrow` ↔ `&T`, `Owned` ↔ `T`, `Unique` ↔ `&mut T` / move.
2. **Perceus Exact Last-Use Placement:**
   - Single backward walk over structured regions (`SWITCH`, `LOOP`, `JOIN`, `WAIT`):
     - `DUP` before non-last uses and when moving a part out of a `Borrowed` owner.
     - `DROP` immediately after exact last use (and at entry of arms that don't use a live value → **frame-limited**).
     - `MEMO_CONSUME` emitted when a suspension's last reference dies at a force.
     - If `has_effectful_drop(T)`: `DROP` carries `IO` effect ordering (never hoists/sinks across IO/Rust/`WAIT`) and is wired explicitly into `WAIT`'s `cancel` branch!
3. **Uniqueness Lattice + FBIP Reuse:**
   - One forward lattice (`Unknown | UniqueSelf | UniqueDeep`), observing `DUP`s of views (weakens owner claim) and `MEMO_CONSUME` (preserves uniqueness when cell is `UniqueSelf`).
   - Pair dying `DROP(x)` with same-size-class `CON(...)` → `REUSE(x, con)` (skipping unchanged fields).
   - Where `UniqueSelf` is statically proven: **zero count check, zero alloc, zero free** (direct in-place overwrite); `MEMO_CONSUME` takes captures + reuses/frees cell without writing `Forced`.
   - Where a library `in_place` promise on a quantity-1 parameter is NOT proven `UniqueSelf`: refuse with 4-field `unsupported (uniqueness)`.
   - Shared branch of `IS_UNIQUE` emits **`idris_rt_unshare`** (decrement with no zero-test or release call, `0008` S2).
4. **Static Constants & Escape Analysis (`0010`):**
   - Pure constant constructors (data & closures) whose `covered_promise(T) == false` and which are not memo/frame cells → read-only `.rodata` globals (`rc == 0`, zero RC ops).
   - Non-escaping fixed-size cells outside loops → stack `alloca` (`rc == 0`, never if `has_effectful_drop` escapes drop order).
   - Non-escaping loop/variable-sized cells → lexical bump arena (`runtime/Alloc/Arenas.cpp`, `rc == 0`; never holding `has_effectful_drop` without a drop list, never crossing `WAIT` unless owned by frame).

#### Layer 4 — Typed SCC Drops (`0008`)
- Generate one non-allocating, non-recursive `llvm.func` per `(Type, Claim)` SCC via iterative Tarjan:
  - Within SCC: tail-continue on first dying child; thread remaining dying children through dead headers via **one intrusive dying list per cell type** (`idris_rt_dying_push`/`next` in `runtime/Rc/Rc.h`) — zero heap allocation, zero frame-stack allocation, O(1) native stack.
  - Across SCCs: direct call descending the DAG (statically bounded native stack).
  - Leaves freed inline (`idris_rt_free_token`); atoms emit zero code; `UniqueDeep` skips all refcount tests; `Foreign` invokes `drop_fn_ptr` and uses `idris_rt_release_deferred` for O(1)-stack interleaved Idris↔Rust drops (`0027`).

---

### 4.6 Tail Calls, Frame Stacks & Direct LLVM IR Lowering (`Tail.cpp`, `EmitLLVM.cpp`, `Driver/`)

- **Constant-free closures & frames (`0003`):** Never capture constants in closures or continuation frames — rematerialize at use sites (preserves LLVM division-by-constant & range folds).
- **TRMC (`0013` §1):** Runs **before `Memory.cpp`** so linear TRMC loops receive FBIP reuse; self-calls inside constructed cells lower to `LOOP` + `CON(..., Hole)` + `FIELD(HoleAddr)` + `STORE(HoleFill)`, and mutual-SCC TRMC passes `HolePtr` via ordinary `TAIL_CALL`.
- **Headerless, linkless LIFO frame stack (`0003` S2):** Runs **after `Memory.cpp`** (so Perceus drops dead values before frame push); `[fields most-aligned first][1/2/4-byte tag at top end]` via `runtime/Alloc/Frames.cpp` (`idris_rt_frame_push`/`top`/`pop`). Zero-byte frames emit no push/pop.
- **Direct LLVM IR (`EmitLLVM.cpp`) — obeying every soundness rule from `0005` & `0009`:**
  - Every internal function uses **`tailcc`**; tail calls emit **`musttail`**; fixed return components dropped across `musttail` equivalence classes (`0009` D15).
  - Emit **`!invariant.group`** on every immutable cell field load (never on memo-mutable or frame loads) **AND** emit **`llvm.intr.launder.invariant.group`** on **EVERY** allocation and cell recycle (`0009` D3 — mandatory for soundness!).
  - Emit `noalias` on claimed counted params **ONLY** when `nofree` holds or allocators stay opaque through O3 (`0009` D2).
  - Keep `idris_rt_cell(size)` (caller writes `{1, info}` header — NEVER inside an `uninitialized` allocator! `0005` bug) and `idris_rt_free_token` **`noinline` opaque through LLVM O3** with `noalias nonnull align 8 allocsize(0) allockind("alloc,uninitialized") "alloc-family"`, then force-inline both in `registerOptimizerLastEPCallback` (`InlineAllocator` + `InstCombine` + `SimplifyCFG`) (`0005` S3).
  - Emit `memory(read)` on pure runtime readers like `idris_rt_big_cmp` (so GVN forwards loads past `ARRAY_SWAP` per `0028` §3.7), `inbounds nuw` on GEPs, `!range` from niches/byte-classes, `noundef` only on guaranteed non-poison values, and `@llvm.prefetch` 16 ahead on structured gathers (`0024` D3). No TBAA (unsound under reuse, `0009`).
  - Disable LLVM host-libm constant folding (`-disable-fp-call-folding`) + `-ffp-contract=off`.
- **Salvaged `Driver/` + `Target/` (~2.8k LOC, MLIR-stripped):**
  - Pre-prepared SHA-256-verified runtime bitcode (`--prepare-runtime`), `LinkOnlyNeeded` before O3.
  - Drop UOp IR completely before LLVM O3 (`RESIDENT-ONCE`).
  - Deterministic XXH3-128 SCC codegen bins (keeping direct `musttail` cycles in one bin), parallel per-bin `LLVMContext` codegen, `DiagnosticInfoStackSize` → exact build-time `built.o` stack plan (hard-error on dynamic `alloca` or non-`musttail` cycle), linked with pinned `lld` + `--icf=all` / `-dead_strip`. ThinLTO reserved as the measured fallback if serial O3 bottlenecks on self-host (`0012`).

---

### 4.7 Future Seams Locked on Day 1 (Zero Future Cutovers)

1. **Sync Rust (`0027`, P0 D92/C2/D20):**
   - Canonical drop-down language (never Go, never raw C FFI).
   - Locked seams: `ForeignT` opaque counted ptr (0 object slots), `has_effectful_drop` → `IO`-ordered drops, `EXT_CALL` with per-arg `Borrow`/`Owned`/`Unique` modes + C2 R4 effect row (never `nosync`/`willreturn`/`mustprogress`), `IDRIS_RT_KIND_FOREIGN` (`#[repr(C)] [header | drop_fn_ptr | object_ptr | borrow_state_ptr | payload]` + `Pin` bit; zero borrow state on constants/statics), `idris_rt_release_deferred`, aligned raw allocator with `allockind`/`alloc-family`, stdout/file flush on all exits (`std::process::exit`), unified LLVM bitcode archive ingestion (`LinkOnlyNeeded` before O3, `rustc` LLVM major ≤ ours, `panic = "abort"`, `-Csymbol-mangling-version=v0`, no static ctors/appending globals/asm).
2. **Thread-per-Core Shards & Async Rust (`0017`):**
   - Locked seams: `WAIT` bit in 5-bit effect mask, 2-branch `WAIT` (`resume`/`cancel`) lowering straight to LLVM `llvm.coro.*` switched-resume coroutines + indirect `musttail` symmetric transfer, `Borrowed` cannot cross `WAIT` without frame-pinned owner, cancel path drops `has_effectful_drop` + owned values, per-shard runtime context struct (handles reserving shard bits above bit 47, 1-word `Waker` = `shard:8 | slot:24 | gen:32`), `Static i` memo arm for per-shard CAF tables, isolated `FORK` operands + post-defunc recursive `unsupported (send)` check. Single-shard programs pay zero overhead; Rust never calls back into Idris; plain non-atomic `++rc` stays sound forever.
3. **10-411 ML / Array Kernels (`0019` + 10-411):**
   - `libs/idris-array` lowers to `ARRAY_BUILD`/`ARRAY_INDEX`/`ARRAY_VIEW`/`REDUCE` + `RANGE`/`BARRIER` on the exact same UOp IR.
   - Rangeify + tiling + fusion + SoA record splitting (`0019`) compile to vectorized LLVM CPU SIMD today, and later emit LLVM NVPTX/AMDGPU or ~250-LOC Metal MSL text directly — plus an optional userspace typed Idris kernel library using dependent shapes & QTT linear tiles.

---

### 4.8 Directory Layout & Hard LOC Budgets

```text
compiler/
  checker/      ~58k LOC  Trimmed Idris 2 QTT checker (stripped of Run.idr proof tax;
                          fixes LinearCheck PLet & As UseSide bugs + keeps patches 171-173)
  uop/         ~11.8k LOC Formalized 45-op Scoped-Region UOp kernel in Idris 2 (18 `--total`
                          modules, 0 escape hatches: ~6.0k reusable IR, Bits, Types, Arena,
                          structural + Perceus verifiers, compact LEB128 `UIR\x01` Wire codec,
                          Codec, Props, Rewrite; ~5.8k dual arena+typed 45-op oracle, universal
                          machine-checked Proofs/WireProofs/LowerProofs, Examples, search suite)
  front/         ~4k LOC  NEW Idris frontend: Profile, Registry, simple total Mono/Growth
                          (no 35k Proof/Growth tower!), TT -> .uir encoder
core/           ~13k LOC  NEW C++ backend (UOp, Props, Rewrite, Layout, Defunc, Opt,
                          Arrays, Memory, Tail, EmitLLVM, Driver, Target) + unit tests
runtime/        ~9.6k LOC SALVAGED freestanding C++ runtime (decoupled from specgen:
                          3 plain hand-maintained headers idris_rt_{ops,records,counting}.h)
libs/           ~2.2k LOC SALVAGED idris-array, idris-linear, idris-hash
tests/          SALVAGED  625 real Idris programs + 72 rejects (with near/) + runtime tests
                          (428 MLIR dialect fixtures deleted; replaced by lean .uir tests)
bench/          SALVAGED  34 benchmarks with C -O2 baselines + run.sh/report.sh
tools/          ~2.5k LOC Streamlined bootstrap.sh (no MLIR!), toolchain.sh, test runner
                          (<600 LOC, fixes all 7 harness lies from 0015 §1!)
upstream/       ~3.5k LOC Pruned patch quilt (<400 L LLVM/Clang, snmalloc, simdutf, minimal Idris)
```

**Deleted completely (~500k+ LOC removed):** `core/` (except salvaged `Driver/`+`Target/`), `compiler/spec/`, `compiler/src/` (replaced by `compiler/front/`), `tools/lanes/`, `harness/` (replaced by lean runner), `proposals/`, `AM_I_BEING_A_GOOD_ORCHESTRATOR.md`, `tests/` MLIR fixtures (`test-idr` + MLIR `upstream-*` tests), and all 76 MLIR patches.

---

## 5. Disposition of Every Proposal (`0000`–`0028`)

Every single proposal was audited before bankruptcy. Nothing real is lost:

- **`0000` (cutover-infer / TYPESAFE)** — **KILLED (MLIR/C++ template slop); core idea ABSORBED.** Deleted: `Kernel.h`, `Parts.h.inc`, `StageLicense`, `EffectRewrite`, `OneOf` ladders, ODS patches 164/165/168/175, Clang patch 176. Kept: UOp result typing is derived once by op construction, closed enum dispatch, non-recursive walks, no pointer-keyed maps over freed IR, Idris patches 171–173.
- **`0001` (proofs-kept)** — **ABSORBED BY DESIGN (Day 1 soundness).** Kept: S1 erased-premise totality gate (unproved erased proofs state nothing — emit checks/crash, never UB), full index/proof retention until bound propagation, constructor-derived Miné DBM zones (direct on UOp, no MLIR `ValueBoundsOpInterface` patch 142).
- **`0002` (parts-borrowed)** — **ABSORBED BY DESIGN (`Memory.cpp` Step 1).** Owner-chain liveness in one backward walk, `Borrowed` vs `Scoped` split (dup part of borrowed, never scoped), per-site convention specialization (≤ 3 versions). Deleted: MLIR borrow-region `idr.lifetime` hacks and `GradeCopies` template plumbing.
- **`0003` (frames-without-constants)** — **SALVAGED + ABSORBED (`Tail.cpp`, `runtime/Alloc/Frames.cpp`).** Headerless, linkless LIFO frame stack already in `runtime/`; never capture constants in closures or frames; accumulator recognition looks through casts.
- **`0004` (consuming-force)** — **ABSORBED BY DESIGN (`UOp` + `Memory.cpp`).** `MEMO_CONSUME` vs `MEMO_RUN`, per-state mutability (`Forced`/by-name immutable), fresh-cell beta reduction, breaking the `(>>)` IO sharing circle.
- **`0005` (single-threaded-allocator)** — **SALVAGED (`runtime/Alloc/Cells.cpp`, `Driver/`).** Static BSS `SingleAllocator` (`Threads::One` vs `Threads::Many`), snmalloc patches 133–135, caller writes `{1, info}` header, opaque `idris_rt_cell` through O3 + post-O3 `InlineAllocator`.
- **`0006` (concat-chains)** — **SALVAGED + ABSORBED (`runtime/Strings/`, `Opt.cpp`).** Variadic `STR_CONCAT`/`IO_PUT`, shown-number algebraic facts (`minusLeads`), linear 4-word `Builder` + `idris_rt_str_grow`, `.into`/`.extend`/`.put` writers (`.put` gated on no crash/diverge/IO), strict acyclic `JOIN` vs cyclic `LOOP`.
- **`0007` (store-as-exchange)** — **ABSORBED BY DESIGN (`Arrays.cpp`).** `ARRAY_EXCHANGE` + `ARRAY_UPDATE`, zero hidden lowering releases, byte-only `idris_rt_memref_copy`, no boxed elements, single-jump inlining. Deleted: MLIR's `!idr.ref`/`wrap`/`unwrap` workaround for `TensorType` vs `MemRefType`.
- **`0008` (typed-drop)** — **SALVAGED + ABSORBED (`runtime/Rc/`, `EmitLLVM.cpp`).** Outlined per-`(Type, Claim)` SCC drops on per-cell-type intrusive dying worklists, zero alloc during drop, `idris_rt_unshare`, `tag`-only headers, `idris_rt_array` vs `idris_rt_object_array`, `Freeing.cpp` stays deleted.
- **`0009` (what-llvm-is-told)** — **ABSORBED BY DESIGN (`EmitLLVM.cpp`).** `!invariant.group` on immutable loads + mandatory `launder.invariant.group` on EVERY alloc/recycle, sound `noalias` gating, sound `noundef`, direct LLVM `allockind`/`alloc-family` (deletes MLIR patch 138!), fixed-result elimination across `musttail` classes, no TBAA.
- **`0010` (static-constants)** — **ABSORBED BY DESIGN (`Rewrite.cpp`, `Memory.cpp`).** Transitive `.rodata` static constants (`rc == 0`) respecting `covered_promise`, 0-word atoms, per-function SCCP, no forgetting casts. Deleted: `idr.static.as_element` & MLIR patch 139.
- **`0011` (buck2-build)** — **KILLED (premature).** Without MLIR's 594 C++ TUs, `specgen`, and `tools/lanes/`, CMake + Ninja + ccache builds our ~13k-LOC `core/` in **seconds**. Keep the clean whole-program-facts → parallel-bin-codegen seam so Buck2 is optional later if ever measured needed.
- **`0012` (self-host)** — **CORE MILESTONE (Rung 6).** Byte-identical `stage 2 == stage 3`, linear backend scaling (`RESIDENT-ONCE`, stamped walks, iterative traversals), whole-module O3 first with LLVM ThinLTO as measured fallback.
- **`0013` (deferred-from-cutovers)** — **ABSORBED / PRUNED.** Absorbed from Day 1: phase-clean value vs memory UOps (O(1) effect queries), distinct cast/repack/build ops, structured metadata (never string-parsed symbols), dense IDs, context-sensitive defunc seam for `MkIO`/IORefs, extensible TRMC/counter-frame seam. Killed: `scf.loop`, dynamic MLIR pipeline, 50-op ODS twins.
- **`0014` (targets)** — **KEPT (Rung 7).** One target table for all 4 targets, static PIE against OS libc only (`--rtlib=compiler-rt`, no GCC), strict-host `overcommit_memory=2` + `ulimit -v` verification on native Linux VMs/hardware.
- **`0015` (tests)** — **ABSORBED (lean runner).** Fix all 7 harness lies immediately: non-common-mode differential testing (pass-skip flag!), `stderr` crash checking, universal `idris_rt_checked.o` on every e2e test, dual literal+stdin `Sem`, programmatic UOp/LLVM property checker, structured `%refuses <rule>`, never use mangled symbol names as filenames. Defer giant 13-family AST fuzzer until after self-host.
- **`0016` (qualification)** — **KEPT (Rung 6/7).** 4-field structured refusals built Day 1; `≤ 2%` best-of-5 vs C parity across all 34 benchmarks; bounded memory (`10^6` vs `10^5` < `2×`); assertions-on shipped toolchain.
- **`0017` (shards)** — **DEFERRED (AFTER-SELF, SEAM LOCKED DAY 1).** All seams locked in §4.7 (`WAIT` effect + 2-branch `WAIT` → `llvm.coro.*`, per-shard runtime struct, handle shard bits > 47, 1-word `8|24|32` waker, `Static i` memo arm, post-defunc `unsupported (send)`). Deleted: MLIR `shard.grid` / `DeviceMappingAttrInterface` ideas.
- **`0018` (sharded-whole-program-compiler)** — **CORE INVARIANTS ABSORBED; FULL SHARDING DEFERRED.** Kept Day 1: XXH3-128 content naming, stripped locations, strict determinism across threads/schedules, SCC parallel codegen bins keeping `musttail` together. Deferred: 4-level disk cache & sharded fixpoint engine until profiled > 5% wall.
- **`0019` (typed-apl)** — **RE-ARCHITECTED ON 10-411 UOp IR (`Arrays.cpp`, Rung 4).** Keeps `libs/idris-array`, unchecked `Index`, strict float left-fold order, SoA record splitting, persistent constant arrays, separate effect-ordered mutable memory, `Faster` hooks. Replaces MLIR's `tensor`/`linalg`/`transform`/One-Shot Bufferize (6 upstream patches!) with 10-411 movement ops + Rangeify + direct LLVM SIMD (+ future NVPTX/AMDGPU/Metal). Sparse tensors (`Stage 6`) deferred post-self-host.
- **`0020` (array-interpreter)** — **DEFERRED (AFTER-SELF, SEAM LOCKED).** Backend stays interpreter-free (only folds primitives via `runtime/`); checker keeps `Core/TT/Stored.idr` arena. Full wavefront evaluator (A1–A6) & REPL (A7) post-self-host.
- **`0021` (flattened-data)** — **SEAM LOCKED (`Layout.cpp`).** Orthogonal layout wrapper on ADT decl, shared slot-sharing algorithm for columnar sum arrays, exclusivity-before-RC pipeline order, single-count relative-offset packed buffer design. Full automatic packing post-self-host.
- **`0022` (typechecker)** — **DEFERRED (AFTER-SELF); BUG FIXES KEPT.** Fix `Core/LinearCheck.idr:143` as-pattern bug immediately; strip `Run.idr` proof bloat; defer smalltt/wavefront/kernel/SMT rewrite until self-host is green and profiled.
- **`0023` (self-host-features)** — **ABSORBED IN FRONTEND (`compiler/front/`).** Frontend-only bounded compilation (D9): `Double` literal `fcmp oeq` chains, single-arm refined match elimination, total growth check (no `Unheaded` crash!), zero-runtime `believe_me` in trusted `base` (`DecEq`), F3–F5 closed-sum images/witness relations implemented cleanly in `compiler/front/` as needed by self-host.
- **`0024` (apple-dmp)** — **SALVAGED + ABSORBED (`Layout.cpp`, `runtime/`, `EmitLLVM.cpp`).** Raw untagged pointers, object-slots-first, no 64B padding, 4 GiB-aligned heap span + frame stacks + native stack in same span, no `DIT`/low-QoS, `@llvm.prefetch` 16 ahead on gathers. Deleted: MLIR `transform.loop.pipeline` / DLTI plumbing.
- **`0025` (fin-words)** — **ABSORBED BY DESIGN (`Layout.cpp`, `Opt.cpp`).** Strict byte classes (`i8`/`i16`/`i32`/`i64`/big — never `i7`/`i15`), generic family-height derivation, 5-class specialization, single-source C++ numeric-domain templates.
- **`0026` (niche-sums)** — **ABSORBED BY DESIGN (`Layout.cpp`, Day 1).** `SumLayout = Single | Tagged | Niched` (Rules A & B, pointer `[0,2)`, big `[0,1)`, thin-cycle boxing N3, shared `idris_rt.h` count-free `static_assert`), zero RC complexity.
- **`0027` (rust-interop)** — **DEFERRED (AFTER-SELF, ALL SEAMS LOCKED DAY 1).** Canonical drop-down language (never Go). Every memory, drop-effect, borrow/pin, `IDRIS_RT_KIND_FOREIGN`, `idris_rt_release_deferred`, aligned-alloc, and unified LLVM bitcode seam locked in §4.7.
- **`0028` (move)** — **ABSORBED BY DESIGN (`Arrays.cpp`, Day 1).** First-class linear `LArray` (no per-op boxed rebuilds), complete pre-RC move algebra with total `ARRAY_SWAP` (0 RC, 0 flow), one O(N) scoped forward walk (F1–F4) before `Memory.cpp`, `memory(read)` on `idris_rt_big_cmp` for GVN forwarding.

---

## 6. Disposition of Top-Level Specs, Skills & Governance Docs

Every non-proposal specification file in the repository was audited alongside `0000`–`0028`:

- **`AGENTS.md`** — **REVISED IN RUNG 0.**
  - **Kept 100%:** The Language (strict subset, eager semantics, totality vs crashes, no Chez oracle, monomorphization + 4-field refusals, frame-limited memory, proper tail calls/TRMC, strict hosts, Unix exit table, single-meaning primitives, Rust-only foreign world), Targets/Toolchain/Static Linking, Two Hosts & Self-Hosting, Zero Erasure, One Fact Held Once, and Upstream Bug Patching discipline.
  - **Deleted:** Every MLIR/ODS/TableGen/`specgen`/`!idr.graded`/`!idr.lifetime`/C++26-concept-ladder/`AnalysisManager` requirement; replaced by `BANKRUPTCY.md` §3–§4.
- **`AM_I_BEING_A_GOOD_ORCHESTRATOR.md`** — **DELETED & SUPERSEDED BY THIS FILE.**
  - **Kept:** Ruthless focus on self-hosting (OCaml model: compile fast, preserve facts, optimize on real measurements), academic research backing, zero ceremony, shared `.toolchain/ccache`, proactive reaping of stale builds, never silently hiding or regressing bugs, type-driven Idris 2 (`Vec`/`Fin`/QTT `0`/`1`/`ω`, zero `believe_me` in our code), fast on both hosts, future fast QTT checker ambition.
  - **Explicitly Repealed (direct causes of bankruptcy):**
    1. *"No blocking on clean / coding mode vs building mode"* (let 11 unbuilt cutovers pile up until `build/dev` failed and Rung 0 fell to 0/10) → replaced by **Always-Green Rungs (§3 #3, §8)**.
    2. *"Code growth is fine ... not lines of code"* → replaced by the **hard 20k LOC ceiling on compiler core (§3 #2)**.
    3. *"Maximally insane compile-time C++ requirement" / "heavy use of templates and concepts" / "mirror MLIR's patterns" / "TableGen from Idris spec"* → replaced by **plain, fast-compiling C++23/26 over flat hash-consed UOps (§3 #1, #4)**.
    4. *Single-checkout concurrent edits (`tools/lanes/`)* → replaced by **disjoint file ownership or standard git branches/worktrees (§3 #6)**.
- **`README.md`** — **REWRITTEN IN RUNG 0.** Remove stale 2026-11-09 broken-cutover status and 52-pass MLIR pipeline description; document the UOp IR → LLVM IR architecture, build commands, and live honest rung status.
- **`FRONTIER.md`** — **DELETED.** Tracking a graveyard of 0/10 Rung 0 and 1/93 Rung 1 failures is dead; each rung's gate is 100% green before the next rung opens.
- **`PINS.md`** — **PURGED (~1,500 LOC → ~150 LOC).** Remove all 76 MLIR patch entries, Clang 176, LLVM 72/75/101, and dead MLIR workarounds; keep exact entries only for surviving LLVM/Clang, `snmalloc`, `simdutf`, and Idris 2 bootstrap patches verified against the new pins.
- **`.claude/skills/representation-first/SKILL.md`** — **KEPT (MLIR section deleted).** Brooks/Pike/Raymond/Torvalds/Minsky/King + Brady TDD stay binding; **delete** `"Map onto MLIR's grain"` (`lines 92–123`) and enforce Brooks's Limit (Insight 16): never replace a simple boundary check with a 10k-LOC template interpreter (`Kernel.h`) or runtime-checked proof tower (`Growth/`), and never embed mutable optimization facts in immutable SSA types.
- **`.claude/skills/testing-by-search/SKILL.md`** — **KEPT 100%.** Winters (assert only the contract, never SSA names/op order/pass names), matklad (oracle + small-scope search + swarm testing + universal `idris_rt_checked.o`), no Chez oracle, and deterministic simulation testing seam for future `0017` Shards.

---

## 7. Toolchain Repin & Upstream Patch Disposition

### Repin Targets (Exact Commit SHAs Verified 2026-12-10 via `git ls-remote`)

- **LLVM (built WITHOUT MLIR — `clang;lld` only!):** `71653467` → **`a0aba9f5545f1c1c1f893aad05ce715311d05bec`** (`main` HEAD)
- **Idris 2 (`third_party/Idris2`):** `708075dc` → **`cecc1d5d9dfda1c976385da7a61c38da631f7b18`** (`main` HEAD)
- **CMake:** `v4.4.5` → **`v4.5.1`** (`2803b0fd98c2b0e000d36ef834cf5c2d4992e653`)
- **simdutf:** `v9.3.3` → **`v9.5.1`** (`9392cd2a86fbf5639facf778f0da6888b19cb90b`)
- **fast_float:** `v8.3.3` → **`v9.0.0`** (`7b546290044a3ad1f44ca7a36f42356048cc4f57`)
- **Already latest:** Ninja `v1.13.2`, Chez Scheme `v10.4.1`, snmalloc `0.7.6`, GMP `v6.3.0`, ryu `4c0618b0`.
- **Submodule removed:** `third_party/modular` (unused).

### Upstream Patch Purge (117 Active Patches / 40,287 Lines → ~10–30 Tiny Patches)

- **DELETED IMMEDIATELY (80 patches, 36,557 lines — 90.7% of all patch LOC!):**
  - All **76 MLIR patches** (36,002 lines).
  - `176-concept-sugar-satisfaction` (187 L, Clang — only triggered by `Kernel.h`).
  - `72-scc-iterator-node-numbers` (208 L, LLVM — replaced by 40-line iterative Tarjan).
  - `75-thread-pool-stack-size` (75 L) + `101-thread-pool-thread-start` (85 L) — replaced by a 50-line `pthread` pool in our driver using `idris_rt_start_thread`.
- **RE-TESTED AGAINST LATEST LLVM `a0aba9f5` (only 5 tiny patches, 385 lines total; delete any upstream fixed!):**
  1. `30-aarch64-sibcall-callee-pop` (94 L)
  2. `157-aarch64-callee-pop-reserved-area` (109 L)
  3. `86-darwin-stack-clash` (69 L)
  4. `121-constant-fold-fp-arguments` (55 L)
  5. `161-function-attrs-argument-modref` (58 L)
- **RE-TESTED AGAINST LATEST RUNTIME / IDRIS PINS:**
  - `snmalloc` (7 patches, 701 L — stays at `0.7.6`, all 7 load-bearing for `runtime/`).
  - `simdutf` (`98-simdutf-constexpr-implementation`, 133 L — test on `v9.5.1`, delete if upstreamed).
  - `Idris2` (24 patches, 2,511 L + staged 171–173 — test against `cecc1d5d`, drop any fixed upstream or only needed by the deleted 35k-line proof tower).

---

## 8. The Always-Green Execution Ladder (Rung 0 → Rung 7)

No rung begins until the previous rung compiles cleanly and passes **100%** of its gate:

- **Rung 0 — Bankruptcy, Salvage & Latest Repin**
  - Tag `archive/mlir-v1` at `afbd3aa26`.
  - Delete MLIR, `compiler/spec`, `compiler/src`, `tools/lanes`, `harness`, `proposals`, MLIR patches, and MLIR fixtures.
  - Decouple `runtime/` from `specgen` (3 clean headers) and build all 3 runtime archives + runtime unit tests green in < 5 s.
  - Start latest MLIR-free toolchain repin (`LLVM a0aba9f5`, `Idris2 cecc1d5d`, `CMake 4.5.1`, `simdutf 9.5.1`, `fast_float 9.0.0`) in parallel while building `core/` against existing `.toolchain/llvm`.
- **Rung 1 — UOp Core + Properties + Rewriter + Direct LLVM IR → Native `hello`**
  - Implement `UOp`, `.uir` text/binary codec, `Props` (`bounds`, `effects`, `has_effectful_drop`, `is_send`), `Rewrite` (`PatternMatcher` + runtime folding), `EmitLLVM` (scalars, strings, bigs, IO, `EXT_CALL`), and salvaged `Driver/`+`Target/`.
  - **Gate:** `.uir` test suite + native `hello` executable builds, passes `idris_rt_checked`, static-linking check, and exact exit-code tests.
- **Rung 2 — ADTs, Niche Layout, Closures, Perceus RC & Tail/TRMC/Frames**
  - Implement `Layout.cpp` (DMP cell order, byte-class numerals, niche sums Rules A & B, thin cycles), `Defunc.cpp` (`knots` refusal), `Memory.cpp` (all 4 steps + `MEMO_CONSUME`), `Tail.cpp` (TRMC + constant-free LIFO frame stacks), and `EmitLLVM.cpp` SCC typed drops + `!invariant.group`/`launder` + post-O3 `InlineAllocator`.
  - **Gate:** Hand-written `.uir` tests for `rbtree`, `binary-trees`, `fib`, `nqueens`, `sift`, mutual tail calls, deep recursion, and `knots` cycle refusal pass 100% under `libidris_rt_checked.a` (zero leaks, zero UAF, zero frame-bound breaches).
- **Rung 3 — Clean Idris 2 Frontend (`compiler/front/`) + Trimmed Checker + Lean Runner**
  - Strip `compiler/checker/` of `Run.idr` proof bloat and fix `LinearCheck.idr:143`.
  - Write `compiler/front/` (~4k LOC): `Profile`, `Registry`, simple total monomorphizer/growth cycle check, erased-premise S1 soundness tagging, TT → `.uir`.
  - Write < 600-LOC test runner fixing all 7 harness lies from `0015` §1.
  - **Gate:** **Rung 0 programs (`hello`, `3SUM`, `leet-*`) = 10 / 10**, core functional `tests/` + `72` reject tests passing.
- **Rung 4 — 10-411 Arrays, Move Algebra & Text Pipelines**
  - Implement `Arrays.cpp` (first-class linear `LArray`, `ARRAY_EXCHANGE`/`ARRAY_SWAP` + O(N) F1–F4 walk, 10-411 movement ops + Rangeify + fusion + SoA records, DBM zone bounds from S1-proved premises) and `0006` text pipelines (`STR_CONCAT`, `Builder`, `.into`/`.extend`/`.put`).
  - **Gate:** All `linarray-*`, `vec-*`, `string-*`, `three-sum` (`Integer` sort within 1.2× `Int`, 0 RC ops/swap), and **625 / 625 `tests/` programs green** under `idris_rt_checked`.
- **Rung 5 — Benchmarks & Optimization Qualification**
  - Run all **34 `bench/` programs** against `clang -O2`, measure honestly, commit `bench/records/`, fix any regression > 2% over C, measure and record stack sizes on arm64 macOS (deleting `idris_llvm_unmeasured_stacks()` for Darwin).
  - **Gate:** 34 / 34 benchmarks passing and competitive with C `-O2`; deterministic builds across thread counts.
- **Rung 6 — Byte-Identical Self-Hosting (`make self`)**
  - Compile `compiler/front` + `compiler/checker` with itself (Stage 1 → Stage 2 → Stage 3), verifying **byte-identical `stage 2 == stage 3`** and fast compilation on both Chez and native.
  - **Gate:** `make self` green on arm64 macOS.
- **Rung 7 — Linux Targets, Then Sync/Async Rust (`0027`), Shards (`0017`), & GPU Kernels**
  - Validate the 3 Linux targets (`x86_64`, `aarch64` 4K/16K) under strict hosts (`overcommit_memory=2`, `ulimit -v`), measure their stack sizes.
  - Unlock Sync Rust (`0027`) → Thread-per-Core Shards + Async Rust (`0017`) → GPU NVPTX/AMDGPU/Metal kernels on the exact same UOp IR with zero IR rewrite.
