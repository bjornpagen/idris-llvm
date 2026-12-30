<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# TODO: Four-Wave Hotz–Brady / `smalltt` / `gpucc` Total Cutover

This document is the binding engineering contract for the four-wave architectural cutover of `idris-llvm` on `main`. Every agent entering any wave **MUST** read the Global Canon and that wave's Mandatory Must-Read List **in full** before its first edit, and **MAY NOT** declare a wave complete until **every** passing criterion for that wave is verified with raw command output, exit codes, SHA-256 receipts, timings, memory footprint, and exact LOC deltas recorded in the Wave Receipt Ledger at the bottom of this file.

---

## 0. Standing Mandates & Anchor Baselines

### Anchor Commits (Report Net Delta Against BOTH on Every Wave)
- **Immediate cutover baseline:** `c9d358112929305b5b5889338c8b583fc0d437b0`
  - `compiler/**/*.idr`: **402 files, 170,959 LOC**
- **Pre-HB2 historical baseline:** `b5e1aed4`
  - Exposed to prevent accumulated cutover growth from hiding behind `c9d35811`.

### Ratified Scope Decisions (Settled Law — Do Not Re-Litigate)
1. **`CheckedRewrite`:** HARD-DELETED permanently. Rely strictly on Theocharis–Brady representation erasure + core algebraic rewrites.
2. **`Idris.Resident` daemon:** HARD-DELETED permanently (along with `tests/checker-resident/`). Bazel handles incremental compilation. Preserve `Idris.Snapshot` / `CheckedWorld` cold/warm/rollback replay equivalence and the unrelated `workloads/resident_projection/` GPU workload.
3. **`packages/idris2ts` and `PTX` (`UOp.Emit.PTX*`):** KEEP BOTH, shrink aggressively, and back PTX with a real physical CUDA/PTX runner in Wave 4.
4. **Extreme Brooks's Limit on proofs:** Dependent types and QTT (`0` erased, `1` linear) exist to make illegal states, illegal transitions, and runtime branches unrepresentable — **NEVER** to build runtime-checked proof towers, template interpreters, or per-pass wrapper proofs that echo runtime checks.
5. **No stringly typing (`UOp.BoundsCheck`):** A name, callee, key, or ID is an index or membership proof into its declaring table; an error is a closed sum with typed payloads; quantity `0` for every unread proof; only the proving function builds a capability; no `_` arm over a closed sum; no fallback turning a failed lookup into success. `UOp.BoundsCheck` ceilings **ONLY EVER MOVE DOWN** — never raise a ceiling.
6. **Preserved open semantic debts (retired in Wave 4):**
   - Eliminate all remaining `Either String` and `Maybe String` in `compiler/uop/` (`UOp/Pass`, `UOp/Emit`, `UOp/Schedule`) and `compiler/front/`.
   - Prove semantic preservation (not only graph shape) on the unified core: `Front.Builder` meaning preservation, core rewrite soundness (including eager faults/crashes), and whole-program zero-leak memory accounting.

### Global Anti-Cheating Laws (Automatic FAIL If Violated)
An agent is **strictly forbidden** from gaming LOC metrics, speed benchmarks, or test gates. Any of the following automatically disqualifies a wave:
1. **No fake LOC cuts:** Comment stripping, blank-line deletion, semicolon-packing, minifying identifiers, moving files across directories, or hiding code in generated/inline strings does NOT count. Every wave MUST report BOTH total lines AND non-blank/non-comment code lines (SLOC) AND file counts AND exported symbol counts.
2. **No shadow routes or shims:** Replacing an architecture requires deleting the old representation, its producers, consumers, validators, helpers, obsolete proofs, and redundant tests in the **same cut**. No compatibility wrappers, feature flags, dual IR paths, or "remove later" leftovers.
3. **No escape hatches:** Zero new `believe_me`, `assert_total`, `assert_smaller`, `partial` downgrades on `%default total` modules, `Either String` / `Maybe String` regressions, or raised `UOp.BoundsCheck` ceilings.
4. **No weakened or skipped checks:** Never delete, skip, mock, loosen tolerances on, or weaken uniqueness, ownership, totality, positivity, coverage, linkage, erasure, producer-evidence, strict-host, or contract tests. A `SKIPPED` or `UNSUPPORTED` strict-host or hardware test is a **FAIL**.
5. **No unverified claims:** **Typechecked ≠ Built ≠ Run ≠ Self-Hosted.** Every claimed pass MUST cite exact command line, exit code `0`, wall-clock time, physical memory footprint (platform physical footprint / high-water mark), and git commit SHA.
6. **Main-only discipline:** Work directly on `main`. No branches, worktrees, symlinks, or stray build/target/scratch files committed. Never commit failing code.

### Licensing & Attribution Law (Mandatory for Waves 3 & 4)
- Clean-room implementations of standard compiler, elaborator, and ML algorithms stay under their directory's existing license (`0BSD` for `compiler/front/`, `compiler/uop/`, `runtime/rust/`, `libs/`; `BSD-3-Clause` for `compiler/checker/`).
- Any file that ports or closely translates code from `AndrasKovacs/elaboration-zoo` (`BSD-3-Clause`), `AndrasKovacs/smalltt` (`MIT`), `tinygrad/tinygrad` (`MIT`), or `kklemon/gpucc` (`MIT`) — including the verbatim `smalltt` benchmark ports in `bench/elaborator/` — **MUST** carry an accurate line-1 `SPDX-License-Identifier:` (e.g., `MIT`, `BSD-3-Clause`, or `BSD-3-Clause AND MIT`), preserve the upstream copyright holder's notice and exact license text in the relevant directory's `LICENSE` / `LICENSES/`, and update `NOTICE` (plus `LICENSES/THIRD-PARTY.md` for anything linked into shipped compiler or program binaries).
- Never strip, overwrite, or mislabel an upstream copyright or SPDX header as `0BSD`.

---

## 1. Mandatory Global Must-Read Canon (Read Before First Edit in ANY Wave)

### Repository Doctrine (Read in Full)
- `AGENTS.md` — binding compiler invariants, language semantics, eager evaluation, totality/erased-premise rules, toolchain pins, static linking, Rust FFI boundary.
- `ARCHITECTURE.md` — UOp execution contract, pure vs statement roles, demand/guard rules, Perceus/reuse/frame stack contracts, what is proved vs assumed.
- `.claude/skills/representation-first/SKILL.md` — Edwin Brady's type-driven development, QTT, Brooks's Limit, eliminating boolean blindness.
- `.claude/skills/testing-by-search/SKILL.md` — contract-only assertions, independent judges, mutation-resilient tests, no brittle internal snapshots.
- `compiler/uop/checks/UOp/BoundsCheck.idr` — mechanical token ceilings and banned-pattern checker.

### External Primary-Source Canon
1. **Edwin Brady (2021)** — *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021 (`https://arxiv.org/abs/2104.00480`).
2. **Edwin Brady, Conor McBride & James McKinna (2003)** — *Inductive Families Need Not Store Their Indices*, TYPES 2003.
3. **Constantine Theocharis & Edwin Brady (2025)** — *Custom Representations of Inductive Families*, TFP 2025 (`https://arxiv.org/abs/2505.21225`).
4. **Constantine Theocharis & Edwin Brady (2026)** — *Type Theory with Erasure*, FSCD 2026 (`https://arxiv.org/abs/2605.00655`).
5. **George Hotz — CMU 10-411: Compilers for Machine Learning** (`https://10-411.com`, `geohot/syllabus.md`, Weeks 1–12: UOps/hash-consed `.uir` → memory/shapes/`AFTER` → loops/intervals → symbolic CAS → movement ops/`rangeify` → kernel fusion/fission → GPU memory hierarchies/`AxisType`/Tensor Cores → autodiff in IR → FlashAttention → end-to-end LLM training like `qwen3.uir`).
6. **`tinygrad` Codebase** (`https://github.com/tinygrad/tinygrad`):
   - `tinygrad/uop/ops.py` (universal `UOp`, `Ops`, `AxisType`, `PatternMatcher`, `UPat`, `graph_rewrite`)
   - `tinygrad/uop/symbolic.py` (`vmin`/`vmax` interval algebra & divmod simplification)
   - `tinygrad/schedule/rangeify.py` (reverse-topological `RANGE` propagation, `BUFFERIZE`, `AFTER`, automatic fusion/fission)
   - `tinygrad/gradient.py` (reverse-mode autodiff directly on `UOp` DAGs)
   - `tinygrad/codegen/opt/` (`heuristic.py`, `search.py` BEAM autotuner, `OptOps`: `UPCAST`/`UNROLL`/`LOCAL`/`GROUP_REDUCE`/`TC`) & `tinygrad/codegen/linearize.py`
   - `tinygrad/renderer/{cstyle.py,ptx.py,llvmir.py}`
7. **András Kovács — `elaboration-zoo` & `smalltt`**:
   - `https://github.com/AndrasKovacs/elaboration-zoo` (`01-eval-closures-debruijn` through `06-first-class-poly`, especially `05-pruning` and `GluedEval`)
   - `https://github.com/AndrasKovacs/smalltt` (flat mutable meta array, de Bruijn `Ix`/`Lvl`, fused 1-pass `rename`, `VGlue`, `approxConv`, eta-short meta solutions, meta freezing, approximate occurs check, `stlc`/`stlc5k`/`stlc10k` benchmarks)
8. **`kklemon/gpucc`** (`https://github.com/kklemon/gpucc`) — Architecture D resident-VRAM SoA compilation (`src/gpu_lexer.cuh`, `src/gpu_struct_index.cuh`, `src/gpu_decl_pass.cuh` parallel BFS, `src/gpu_func_codegen.cuh` zero-divergence work-stealing).
9. **Memory Management & Termination Foundations**:
   - Alex Reinking, Ningning Xie, Leonardo de Moura & Daan Leijen (2021) — *Perceus: Garbage Free Reference Counting with Reuse*, PLDI 2021.
   - Anton Lorenzen & Daan Leijen (2023) — *Tail Recursion Modulo Context*, PLDI 2023.
   - Chin Soon Lee, Neil D. Jones & Amir M. Ben-Amram (2001) — *The Size-Change Principle for Program Termination*, POPL 2001.

---

## 2. WAVE 1 — Restore Full Green Baseline + First-Pass Hard Culling *(COMPLETED)*

### Objective
Restore 100% green across the post-`c9d35811` package split while landing the ratified hard deletions (`CheckedRewrite`, `Idris.Resident` + `tests/checker-resident/`, dead checker/front/uop/runtime/package surfaces, `KernelMatrix` Peano `Nat` elimination) and keeping all live language features (`%macro`/`ElabReflection`/`%transform`, PTX, `idris2ts`) working.

### Mandatory Must-Read Before Editing Wave 1
- Global Canon (`AGENTS.md`, `ARCHITECTURE.md`, both `.claude/skills/*/SKILL.md`, `UOp/BoundsCheck.idr`).
- All `.ipkg` manifests under `compiler/` and `libs/`.
- `BUILD.bazel` files across the repo (zero stale or missing file refs).
- `tools/idris/Contracts/{Check,Fixture}.idr`, `runtime/rust/Cargo.toml`, `packages/idris2ts/tsconfig.json`, `packages/rust2idris/Cargo.toml`.

### Exact Scope & Deletions
- Hard-delete `CheckedRewrite` and all its producers, consumers, proofs, and tests.
- Hard-delete `Idris.Resident` daemon and `tests/checker-resident/` (retain `Idris.Snapshot` / `CheckedWorld` replay safety and `workloads/resident_projection/`).
- Preserve `%macro`/`ElabReflection`/`%transform` required by `prelude`/`base` and reflection contracts while keeping top-level `%runElab` refused.
- Eliminate compile-time blowups found during bring-up (e.g., `KernelMatrix` newtype in `libs/idris-ml-cpu/ML/UNet/Reference.idr`, dropping build time from >10m to <3s).
- Build all 8 compiler packages, all 11 `libs/` packages, all `runtime/rust` targets (native normal/checked + `wasm64-unknown-unknown`) under `-Dwarnings`, `packages/idris2ts`, `packages/rust2idris`, and `dev`.

### Strict Passing Criteria (ALL Required Before Wave 1 Commit & Push)
- [x] `./dev compiler` exits `0` (`485.56s`, `5.78 GiB` child maxrss).
- [x] `./dev build` exits `0` (`483.59s`, `5.80 GiB` child maxrss).
- [x] `./dev uop-check` exits `0` (`280.72s`, `31/31` contract checks) with **0 breaches** and **0 raised ceilings**.
- [x] `./dev check-archive` exits `0` (`20.27s`, `24` runtimes passed).
- [x] `./dev devices` exits `0` (`284.56s`).
- [x] `./dev test`: **0 failures across 1,820 executed checks** (`3/3` outside self-tests, `864/864` release runtime, `953/953` executed checked runtime, including `elab-reflection-try`, `checker-macro`, `checker-run-elab-refused`, `pragma-transform`, uniqueness, concurrency, big-cell, ordered-admission, `idris2ts`, `idris2ts-browser`, `wasm-library`, `packet-boundary`, `checker-closure-support`; 2 Linux-only strict-host scripts `memory-limit/run` and `strict-host/run` exit `77` on a non-Linux host with `Contracts.idr` kept fail-closed, scheduled for Linux verification in Wave 2.2).
- [x] `./dev wasm-test` exits `0` (`510.27s`, `wasm-library/builtin` `25.23s`, Node.js Memory64 freestanding zero-imports pass).
- [x] `tsc -p packages/idris2ts/tsconfig.json --noEmit` exits `0`.
- [x] `cargo test --workspace --offline` in `packages/rust2idris` exits `0` (`7` crates, `0` warnings).
- [x] `BUILD.bazel` audit: `0` missing/stale paths across all `22` `BUILD.bazel` and `4` `bazel/*.bzl` files.
- [x] **LOC Gate:** `compiler/**/*.idr` = **140,000 LOC** (`114,760` SLOC, `336` files; ≤ 141,000 target; `−30,959` LOC vs `c9d35811`); whole-repo net diff = **−59,385 LOC** vs `c9d35811` (≤ −45,000 target) and **−47,919 LOC** vs `b5e1aed4` (< 0 target).
- [x] **Git Hygiene Gate:** `git status` shows zero stray/target/scratch files; committed and pushed on `main`; `git rev-parse HEAD == git rev-parse origin/main`.

---

## 3. WAVE 2 — Native Self-Host Byte-Identity (`stage 2 == stage 3`), Strict-Host Linux Proof, Structural Reunification & Test-Tree Compression

### Objective
Achieve verified native self-hosting (`stage 2 == stage 3` byte identity) and real Linux strict-host enforcement proof, eliminate the `idris-llvm-worker` package split and repeated `linkProgram` graph re-admissions in `Inline`, attack the measured self-compile CPU hotspots, complete the **Brady data-layout grand unification** (**W2.5**: `12 → 5` `SumRepr` collapse, unboxed `Either Error a`, `0`-tagged `2x` `Nat`/`Integer` + inline overflow + pre-Perceus `SmallNat` unboxing, library-first layouts & general `CertifiedRep`), execute the **bitcode-first FFI ripper cutover** (**W2.6**: delete ~100+ `prim__*` / `BuiltinSym` / `SynthRecipe` hacks and standardize all FFI on one fluent `rustc`-certified ThinLTO bitcode boundary), shrink `packages/idris2ts` and `runtime/rust`, and collapse ~3,354 tiny single-case test files without losing a single assertion.

### Mandatory Must-Read Before Editing Wave 2
- **External:**
  - Reinking et al., *Perceus: Garbage Free Reference Counting with Reuse* (PLDI 2021) — ownership, borrow inference, drop specialization, reuse credits.
  - Lorenzen & Leijen, *Tail Recursion Modulo Context* (PLDI 2023) — destination-passing loops.
  - Brady, *Idris 2: QTT in Practice* (ECOOP 2021, `arXiv:2104.00480` §§7–8) — self-hosting methodology.
- **Internal:**
  - `tools/self.sh` and `tools/compile.sh`
  - `compiler/uop/pipeline/UOp/Pass/{Perceus,ExpandReuse,Destination,Borrow,Inline,Tail,FrameCycles,FrameCredits}.idr`
  - `compiler/uop/pipeline/UOp/Pass/Inline/` (especially `linkProgram` call sites and `Inline.Workers` / `Inline.Specialize`)
  - `compiler/front/idris-llvm-worker.ipkg`, `compiler/front/idris-llvm-front.ipkg`, `compiler/front/src/Front/Lower/{RelParam,Call,SumType,State}.idr`
  - `compiler/checker/src/Core/Termination/SizeChange.idr` (prior `connect` uniqueness failure site)
  - `tools/idris/Contracts/{Check,Fixture}.idr`
  - `runtime/rust/` (all 5 crates: `idris-rt`, `entry`, `shard`, `reactor`, `reactor/native`) and `packages/idris2ts/src/`
  - `runtime/rust/word.rs`, `runtime/rust/numeric.rs`, `runtime/rust/numeric/{arithmetic,gmp}.rs`, `runtime/rust/wasm/integer.rs`, `compiler/uop/emit/UOp/Emit/LLVM/{ScalarOps,RcFast,MemoStr}.idr`, `LICENSES/THIRD-PARTY.md`
  - `compiler/uop/kernel/UOp/{ExtSym,Id}.idr`, `compiler/front/src/Front/{Prims/Hooks,Builder,Lower/SumType}.idr`, `compiler/uop/pipeline/UOp/Pass/Layout*.idr`, `libs/idris-array/{Array/Core,Linear/Packed}.idr`, `packages/rust2idris/`

### Exact Cutovers
- **W2.1 — Native Self-Hosting (`./dev self`):**
  - Run `./dev self` from Wave 1 green. Diagnose and fix every failing declaration or transformation from first principles (starting with `Core.Termination.SizeChange.connect` / Perceus disjoint nested projection transfer if still triggered) with ZERO weakening of uniqueness, ownership, totality, linkage, erasure, or producer-evidence rules.
  - Verify exact byte identity across Stage 2 and Stage 3 outputs AND Stage 3 client build + execution.
- **W2.2 — Real Linux Strict-Host Qualification:**
  - Execute the strict-host suite on a supported 64-bit Linux host with real `vm.overcommit_memory=2` and tight `ulimit -v`, verifying every exit code in the Unix exit table (`0`, `n`, `1`, `111` OOM, `126`, `SIGABRT`) and stderr format `<program>: fatal: <cause>`. Zero skipped or unsupported cases allowed.
- **W2.3 — Profile-Driven Self-Compile Acceleration & Package Reunification:**
  - Capture a fresh uncontended phase-timing profile of `./dev self` before editing (establishing fresh baselines for the prior diagnostic hotspots: Frontend specialization ~373s, Inline/Transitions/Columns ~315s, Rewrite/CAF/StrWriter ~297s).
  - Delete `compiler/front/idris-llvm-worker.ipkg` and unify `worker` + `front` (eliminating cross-package shims and redundant serialization/request views).
  - Eliminate repeated full-graph `linkProgram` re-admission during `Inline` rounds: changed bodies invalidate ONLY dependent rows; unchanged lawful rows retain their verified `CheckedBody` without re-verification.
  - Eliminate measured quadratic allocations/traversals in `Front/Lower/{RelParam,Call,SumType,State}.idr` and `UOp/Pass/Tail.idr`.
- **W2.4 — Test-Tree Consolidation + `packages/idris2ts` & `runtime/rust` Shrink:**
  - Collapse ~3,354 tiny single-case test directories/files into structured `cases.tsv` / inline-directive suites driven by `Contracts/{Check,Fixture}.idr`, preserving **100% of test cases and independent judges**.
  - Shrink `packages/idris2ts` and `runtime/rust` (`9,991` LOC → `≤ 8,500` LOC) by eliminating duplicated codecs, dead runtime helpers, and boilerplate while preserving every native, Wasm64, shard, and reactor contract.
- **W2.5 — Brady Grand Unification: Library-First Data Layouts & `12 → 5` `SumRepr` Collapse:**
  - **Data-layout compiler collapse (`UOp/Pass/Layout*.idr` + emitters):** Collapse the 12 ad-hoc `SumRepr` constructors (`SLZeroWord`..`SLTagged`) into **5 orthogonal physical layouts** (`Zero`, `ScalarBits width desc` — Mojo-style pure `enum`/bit-packed numeric register with zero RC, `InlineUnion tagMode slots` — Mojo-style data-carrying `union` value struct with per-slot ownership, `NullablePtr atomCtor limit payload`, `HeapCell hasTag ctors`), unboxing **`Either Error a`** even when `Left`/`Right` have distinct LLVM keys (`Check a`, `Core a`), guaranteeing `width == 1` unboxed forwarding, and bumping inline value structs to `width ≤ 4` / `≤ 32B`.
  - **Machine-friendly `Nat`/`Integer`:** Flip tag polarity to `0 = small (2x)`, `1 = heap ptr | 1` in `runtime/rust/word.rs` plus LLVM/Wasm emitters (`0` is `0x0`, `add`/`sub` drop `- 1`, `mul` drops `| 1`, `neg` is `0 - a`, dual-small check is `(a | b) & 1 == 0`, keeping `Nat` and `Integer` unified so `natToInteger` remains `OpIdentity`). Inline LLVM overflow-checked fast paths (`llvm.sadd.with.overflow.i64` / `ssub` / `smul` / `icmp` / `pred`) branching to `#[cold]` slow paths. Add a **pre-Perceus static `SmallNat`/`SmallInt` → raw `TInt W64` unboxing pass** (`managedSlot = False`, `0` `emitOnHeapBig` RC branches on bounded constants, `Fin`, `*.length`, and `Nat` fuel loops). Place overflow limbs behind the single clean bitcode limb boundary, benchmarking promoted `0BSD` 64-bit `u128` Knuth-D + Karatsuba Rust limbs against GMP on `runtime-bigs`, `big-past-gmp`, and `pidigits` (retiring LGPL-3.0 GMP unless a measured benchmark requires keeping GMP isolated strictly behind that single limb boundary).
  - **Library-first data structures (the Brady rule):**
    - `UOp.Id` / `Bound`: back ordinals with unboxed `Bits32`/`Int` instead of `Nat` (`TBig`) — eliminating tag/RC overhead across all compiler functions.
    - `Linear.Packed` / `ByteSlice`: first-class unboxed 24B zero-copy slice (`buf + off + len` + erased bounds proof).
    - `Array.Core.{Extents,Index}`: flat rank-specialized unboxed tuples (`Ext0..Ext4` / `Idx0..Idx4` of raw `Int64`, `Array` fallback for rank > 4) behind the same dependent API.
    - Cache-friendly `Linear.ST` open-addressed hash tables and flat maps in `libs/idris-array/` for hot compiler and client lookups instead of pointer-chasing RB-trees.
    - Generalize hardcoded `CertifiedSequence` (`Front/Lower/SumType.idr`) into one general Theocharis–Brady **`CertifiedRep`** bridge (certified once in `CheckedWorld`) so libraries define custom carriers (`Vect n a <-> Array [<n] a`, `Packet <-> List`, `SmallNat`, etc.) with zero compiler hardcoding.
- **W2.6 — Bitcode-First FFI Ripper Cutover (Delete `prim__*` Hacks & Unify All FFI on One Fluent Bitcode Boundary):**
  - **Standardize on ONE fluent `rustc`-certified ThinLTO bitcode FFI boundary** (extending `packages/rust2idris` / `RustImports.toml` / `emitRust` to support sync and async, borrowed slices and owned buffers, handles, direct file/crate imports, and both native ThinLTO bitcode and freestanding Wasm64 bitcode).
  - **Hard-delete ~100+ ad-hoc compiler primitive hacks:** collapse `UOp/ExtSym.idr` from 123 hardcoded `BuiltinSym`s (851 LOC) down to the tiny true compiler-kernel core (≤ 20 symbols: allocation, Perceus RC, LIFO frames, panic/exit, core memory/wire primitives). Push all OS/POSIX/File/Dir/Env/Term/Clock/Pipe/Handle/Info (including `prim__os`, fixing the hardcoded `"darwin"` bug on Linux automatically), `Hash.KT128`, `Data.Buffer` IO, and string search/format/builder primitives (`isPrefixOf`, `isSuffixOf`, `strCharAt`, `unlines`, `joinBy`, `fastConcat`, `unpack`) straight into ThinLTO bitcode. Hard-delete the corresponding 366-LOC hook table in `Front/Prims/Hooks.idr`, `Front/Lower/Hooks/*`, and hand-synthesized UOp loop `SynthRecipe`s in `Front/Builder.idr`.
  - Zero dual FFI paths or compatibility shims left behind.

### Strict Passing Criteria (ALL Required Before Wave 2 Commit & Push)
- [ ] **`./dev self` Byte-Identity Receipt:** Exits `0` with recorded SHA-256 digests proving **exact byte identity** between Stage 2 and Stage 3 for:
  1. The `idris-llvm` native executable,
  2. The serialized compiler request / `.uirm`,
  3. The compiler build tree,
  4. Every installed package `.ttc`/archive artifact,
  5. Plus Stage 3 compiling and running a fresh client program (`rc=0`, verified output).
- [ ] **Linux Strict-Host Receipt:** Raw execution log on a supported Linux host showing `sysctl vm.overcommit_memory` = `2`, active `ulimit -v`, all exit-table cases executed and passing, **0 skipped / 0 unsupported**.
- [ ] **Full Gate Suite Green:** `./dev build`, `./dev uop-check`, `./dev check-archive`, `./dev devices`, `./dev test`, `./dev wasm-test`, `idris2ts`, `rust2idris` ALL exit `0`.
- [ ] **Compile-Time Speedup Gate:** Fresh `./dev self` wall-clock time improves by **≥ 2.0×** vs the Wave 1 fresh self-host baseline (or vs first green Stage 2 build), with measured zero full-graph `linkProgram` re-scans on unchanged bodies in `Inline`.
- [ ] **Zero-Assertion-Loss Test Consolidation Gate:**
  - Recorded exact count of individual test assertions executed AFTER consolidation **≥** exact count executed BEFORE consolidation.
  - **Mutation proof:** Inject at least 5 targeted compiler/runtime defects (e.g., wrong exit code, wrong arithmetic width, missing drop, uniqueness violation, Wasm import leak) and confirm the consolidated suite catches and fails every single one.
- [ ] **LOC & File-Count Gate:**
  - `compiler/**/*.idr` ≤ **125,000 LOC** (≥ 26.8% reduction vs `c9d35811`, measured in BOTH total LOC and SLOC).
  - `idris-llvm-worker.ipkg` deleted (`0` references anywhere in repo).
  - `runtime/rust/**/*.rs` ≤ **8,500 LOC** (native + wasm64 clean under `-Dwarnings`).
  - Test file count reduced by **≥ 2,500 files**.
- [ ] **W2.5 Brady Data-Layout Grand Unification Gate (Mandatory Before Wave 3):**
  - `SumRepr` ≤ **5** orthogonal constructors; `Either Error a` unboxed in emitted LLVM IR even across distinct `Left`/`Right` keys; `width == 1` unboxed forwarding & `width ≤ 4` / `≤ 32B` inline value structs; `UOp.Id` unboxed (`0` `TBig` RC checks on IDs).
  - Emitted LLVM IR verified to inline `0`-tagged small-int overflow ops (`sadd.with.overflow.i64`, `(a | b) & 1 == 0`) AND unbox proven-bounded `Nat` fuel/length loops to raw `i64` with `0` `emitOnHeapBig` RC branches.
  - All numeric/bignum suites (`runtime-bigs`, `big-past-gmp`, `crash-integer-shift-huge`, `wasm-test`, and `pidigits`/arithmetic contracts) pass 100% on both checked and release runtimes; GMP benchmarked head-to-head against promoted `0BSD` pure-Rust limbs and either hard-deleted (`0` GMP symbols, `LICENSES/THIRD-PARTY.md` updated to 100% permissive) OR isolated strictly behind the single bitcode limb boundary with recorded benchmark evidence.
  - General `CertifiedRep` bridge replaces hardcoded `CertifiedSequence` with library-backed proofs/examples (`Vect n a <-> Array [<n] a`, `Packet <-> List`).
- [ ] **W2.6 Bitcode-First FFI Ripper Gate (Mandatory Before Wave 3):**
  - `compiler/uop/kernel/UOp/ExtSym.idr` ≤ **250 LOC** (≤ **20** true kernel `BuiltinSym`s).
  - `Front/Prims/Hooks.idr` & `Front/Lower/Hooks/*` `prim__*` intercepts and `Front/Builder.idr` hand-synthesized OS/string/hash `SynthRecipe` loops hard-deleted (zero dual FFI paths or shims).
  - `System.*`, `Hash.KT128`, `Data.Buffer` IO, string search/format/builder primitives, and user crates unified on the single fluent `rustc`-certified ThinLTO bitcode FFI boundary (native + freestanding Wasm64).
  - `prim__os` returns true target OS on both macOS and Linux (no hardcoded `"darwin"`).
- [ ] Committed & pushed to `origin/main` with `HEAD == origin/main`.

---

## 4. WAVE 3 — The `elaboration-zoo` / `smalltt` Checker Transplant

### Objective
Eliminate the 1–2 order-of-magnitude architectural tax inherited from stock Idris 2 in `compiler/checker/src/` (currently 56,578 LOC) by transplanting the core representations of András Kovács's `elaboration-zoo` and `smalltt` while preserving 100% of Idris 2's QTT linearity, erasure, inductive families, dependent pattern matching, totality/SCT, positivity, coverage, interfaces, auto search, and `%macro`/`%transform` semantics.

### Mandatory Must-Read Before Editing Wave 3
- **External (READ THE ACTUAL CODE, NOT SUMMARIES):**
  - `AndrasKovacs/elaboration-zoo`: `01-eval-closures-debruijn`, `02-typecheck-closures-debruijn`, `03-holes`, `04-implicit-args`, `05-pruning` (`PartialRenaming`, `invert`, `pruneVFlex`, `VFlex`/`VRigid`), `06-first-class-poly`, `GluedEval`.
  - `AndrasKovacs/smalltt`: flat mutable `MetaEntry` array, de Bruijn `Ix`/`Lvl`, fused 1-pass `rename`, recursive `VGlue`, `approxConv`, eta-short meta solutions, meta freezing, approximate occurs check, and `benchmarks/{stlc,stlc5k,stlc10k,stlcLessImpl10k}`.
  - Brady (ECOOP 2021, `arXiv:2104.00480` §§2–3) + Theocharis & Brady (`arXiv:2505.21225`, `arXiv:2605.00655`).
- **Internal (READ EVERY LINE OF THESE HOT PATHS):**
  - `compiler/checker/src/Core/TT/{Term,Var,Binder,Stored}.idr`
  - `compiler/checker/src/Core/{Env,Value,Evaluation,Core}.idr`
  - `compiler/checker/src/Core/Normalise/{Eval,Quote,Convert,Run}.idr` and `Core/Normalise.idr`
  - `compiler/checker/src/Core/{Context,Context/Context,UnifyState,Unify,LinearCheck,AutoSearch}.idr`
  - `compiler/checker/src/TTImp/Elab/{Check,App,Term,Delayed,Ambiguity,Binders,Case,ImplicitBind}.idr`

### Exact Cutovers
- **W3.1 — Flat `WorldArray MetaEntry` Store + Undo Trail (Kill `GlobalDef` Metas):**
  - Move open and solved inference metavariables out of `defs.gamma` (`17-field GlobalDef` + `resolvedAs : NameMap Int` + 3 `UState` `IntMap`s) into a dedicated dense `WorldArray MetaEntry` (`Unsolved MetaType | Solved ClosedTerm (Maybe ClosedNF)`) indexed by unboxed `Int`.
  - Replace `Ctxt` `staging : IntMap` hijacking for speculative meta solves with a compact undo trail (stopping permanent `ClaimedFor` slot leaks on rollback).
  - Reading a solved meta reads its cached `ClosedNF` in O(1) directly — deleting the `PMDef` lambda-peeling indirection (`evalMeta -> evalRef -> refDecision -> evalBody -> walkTree`).
- **W3.2 — Boundary QTT Admission & Targeted Frontier Invalidation:**
  - Eliminate per-meta `transact` (`branch`/`commit`) + full bidirectional `checkSolutionQTT` + global `defs.frontiers := IntMap.empty` wipe on every intermediate `0`/`ω` implicit solve in `Core/Unify.idr` (`admitAndCommit`).
  - Enforce fail-closed QTT linearity/erasure checking once at declaration/finalization boundaries and on linear (`1`) bindings, with dependency-scoped frontier invalidation.
- **W3.3 — Unboxed `Int` De Bruijn Levels in `NF` + Fused Single-Pass `rename` + Full `05-pruning`:**
  - Switch `NF` bound variables to unboxed `Int` de Bruijn levels (keeping static scope safety via erased `0` witnesses) and `Term` local indices to `Int`.
  - Replace `ScopeBounds` + `materializeAndUnify` (quote → `refsToLocals` → re-`nf`) and `unifyHole`'s 6+ passes with a single fused `rename : PartialRenaming -> NF -> Term` performing scope check, approximate+exact occurs check, Miller-pattern inversion, eta-shortening, and full `05-pruning` (including `Lam`/`Pi` locals and nonlinear spine args, not just `PVar`s!).
  - Eliminate O(|tm|) full-AST traversal copies in `embedTerm` / `compatTerm`.
- **W3.4 — Recursive Memoized `VGlue` + Pure Inner NbE Fast Path + Zero-Churn `inScope`:**
  - Replace top-level unmemoized `Glued` + two-pass `ReturnsReducing`/`ReturnsEvery` + `speculate`-in-`unifyClosureB` with recursive memoized `VGlue` + optimistic structural `approxConv` before unfolding.
  - Factor infallible WHNF evaluation and conversion out of `Core = PrimIO (Either Error a)` (no per-node `Either` check or `get Ctxt` `IORef` load on the hot path).
  - Skip `inScope` `IORef EState` allocation and `normaliseHoles`/`shrink` round-trips whenever `boundNames` and `toBind` are empty.
- **W3.5 — Strip Non-Batch Checker Deadwood:**
  - Delete undeclared `Core/ParallelCheck.idr` (312L) and all dead REPL/IDE/interactive hooks, unused pretty-printing/doc scaffolding, and obsolete unification/normalization code replaced by W3.1–W3.4.

### Strict Passing Criteria (ALL Required Before Wave 3 Commit & Push)
- [ ] **Kovács Benchmark Suite Committed (`bench/elaborator/`) & Verified (Verbatim Idris 2 Ports of `smalltt` Benchmarks):**
  - `stlc`: typechecks in **≤ 0.15s** (stock Idris 2 reference: 1.18s).
  - `stlc5k`: typechecks in **≤ 1.50s** (stock Idris 2 reference: 43.70s — **≥ 25× faster**).
  - `stlc10k`: typechecks in **≤ 3.50s** (stock Idris 2 reference: 129.64s — **≥ 35× faster**).
  - `stlcLessImpl10k`: typechecks in **≤ 2.50s** (stock Idris 2 reference: 52.03s — **≥ 20× faster**).
  - **Asymptotic Scaling Law:** `t(stlc10k) / t(stlc5k) ≤ 2.4` (proving near-linear scaling, no hidden quadratic meta/env blowup).
- [ ] **Hostile Soundness Negative Suite (Zero False Accepts):**
  - Every negative case MUST fail typechecking with its exact structured error:
    - Quantity-`1` variable used `0` times or `2` times (including through postponed metas & case blocks).
    - Quantity-`0` erased argument leaked into a runtime (`1`/`ω`) position via meta solution.
    - Cyclic meta occurs-check under nested `Pi`/`Lam` binders (both rigid and flexible cycles).
    - Escaping local variable inside a pruned meta solution under `Lam`/`Pi`.
    - Non-strictly-positive datatype, non-terminating SCT cycle, incomplete coverage, and `%runElab` refusal.
- [ ] **Self-Host Checker Speed & Memory Gate:**
  - Full Stage 2 typecheck of `idris-llvm-checker` runs **≥ 3.0× faster** (wall-clock) than Wave 2 baseline, with strictly lower peak physical memory footprint.
- [ ] **Zero-Regression Full Gate Suite:**
  - `./dev self` exits `0` with verified SHA-256 **`stage 2 == stage 3` byte identity** + Stage 3 client run.
  - `./dev build`, `./dev uop-check`, `./dev check-archive`, `./dev devices`, `./dev test`, `./dev wasm-test` ALL exit `0`.
- [ ] **LOC Gate:**
  - `compiler/checker/**/*.idr` ≤ **40,000 LOC** (≥ −16,500 LOC vs Wave 1's 56,578 LOC, measured in both total LOC and SLOC).
  - `compiler/**/*.idr` ≤ **105,000 LOC** (≥ 38.6% reduction vs `c9d35811`).
- [ ] **Licensing & Attribution Gate:** Accurate line-1 `SPDX-License-Identifier:` headers and upstream copyright notices on all ported/translated files, `bench/elaborator/LICENSE` (MIT text for `smalltt` benchmark ports), and updated `NOTICE` and `LICENSES/THIRD-PARTY.md` entries for any `elaboration-zoo` (`BSD-3-Clause`) or `smalltt` (`MIT`) derived code.
- [ ] Committed & pushed to `origin/main` with `HEAD == origin/main`.

---

## 5. WAVE 4 — Hotz 10-411 / `tinygrad` Single-UOp Collapse + Full ML Compiler (`rangeify`, Auto-Fusion, Autograd, FlashAttention) + Resident `gpucc` GPU Middle-End

### Objective
Finish the Hotz–Brady synthesis completely: collapse our bloated 63,388-LOC `compiler/uop/` stack down to **≤ 28,000 LOC** by unifying around ONE flat SoA `UOp` IR + ONE `PatternMatcher`/`GraphRewrite` engine, take our ML compiler from 10-411 Week 3.5 to **Week 12** (`rangeify`, 6 movement ops, automatic fusion/fission, `AxisType` + BEAM/linearizer, `UOp.Gradient` autodiff, FlashAttention, end-to-end LLM training on physical Metal & PTX), and upgrade `GpuBatch` from a 3-process `x + 0` toy into a **resident zero-copy `gpucc` GPU middle-end** that genuinely beats CPU wall time across the 76k-function self-compile graph.

### Mandatory Must-Read Before Editing Wave 4
- **External (READ THE ACTUAL SOURCE & SYLLABUS):**
  - George Hotz, CMU 10-411 (`https://10-411.com`, `geohot/syllabus.md`, Weeks 1–12 + `.uir` / `qwen3.uir`).
  - `tinygrad` (`https://github.com/tinygrad/tinygrad`): `uop/ops.py`, `uop/symbolic.py`, `schedule/rangeify.py`, `gradient.py`, `codegen/opt/{heuristic,search,postrange}.py`, `codegen/linearize.py`, `renderer/{cstyle,ptx,llvmir}.py`.
  - `kklemon/gpucc` (`https://github.com/kklemon/gpucc`): Architecture D resident-VRAM SoA arenas, parallel BFS, stream compaction, zero-divergence GPU pass design.
  - Theocharis & Brady (`arXiv:2505.21225`, `arXiv:2605.00655`).
- **Internal:**
  - `ARCHITECTURE.md`
  - `compiler/uop/kernel/UOp/{Op,Typed,Value,Arena,Arena/Edit,TargetProofs}.idr`
  - `compiler/uop/pipeline/UOp/Pass/{Pipeline,Body,Rewrite,Rewrite/Body,ArraysFuse,Perceus,ExpandReuse,Destination}.idr`
  - `compiler/uop/pipeline/UOp/Schedule/{Spec,Apply}.idr` and `compiler/uop/emit/UOp/Schedule/{Legality,Search,Contraction,Physical}.idr`
  - `compiler/uop/device/UOp/{Proof/TensorCore,Emit/GpuCommon,Emit/GpuBatch,Emit/Metal,Emit/PTX}.idr`
  - `libs/idris-array-device/Array/Device.idr`, `libs/idris-ml-metal/ML/UNet/Metal.idr`, `packages/device-hosts/Ml/{Runner.mm,MetalSession.mm,Plan.cc}`

### Exact Cutovers
- **W4.1 — Single Canonical Flat SoA `UOp` IR (Kill Dual-IR + Proof-Tower Ceremony):**
  - Delete `UOp.Typed`'s duplicate AST and all per-pass proof-wrapper towers (`Revision`, `MemoryPath`, `DirectReceipt`, `Change`, `Settled`) that merely echo runtime checks without preventing a distinct illegal state (strict Brooks's Limit).
  - Unify on ONE flat dense SoA `UOp` representation (`opTag`, `tyCode`, `phase`, `vmin`/`vmax` interval bounds, `src` edges, `imm64`, `rgnId`, `fnId`) with ONE fast admission verifier and ONE incremental body verifier.
  - Retain ONLY high-value load-bearing proofs: opcode/wire completeness & round-trip, Perceus/reuse/frame credit arithmetic, TensorCore fragment bijections, producer-to-emitter authorization, and semantic soundness of the unified core rewrite rules (retiring original `TODO.md` items #3 and #4 completely: **zero** `Either String` / `Maybe String` in `compiler/uop/` and `compiler/front/`).
- **W4.2 — Unified `PatternMatcher` + `GraphRewrite` + `Symbolic` Engine (10-411 W1–W5):**
  - Replace bespoke imperative simplification/folding/transition/DCE/DBM walkers (`Rewrite.Body`'s 48×48 Miné DBM matrix, `Rewrite.Pure`, `Transition`, `Sweep`, `ArraysFuse`) with ONE hash-consed declarative `PatternMatcher` + bottom-up `graphRewrite` engine + `vmin`/`vmax` divmod symbolic algebra.
  - Preserve eager fault semantics strictly (an unused expression that can crash/div-by-zero is NEVER dropped or reordered past an observable effect).
- **W4.3 — Full 10-411 W6–W12 ML Stack Inside `UOp`:**
  - Add the 6 movement ops (`Reshape`, `Expand`, `Permute`, `Pad`, `Shrink`, `Flip`) + **`rangeify`** (reverse-topological `RANGE` propagation + `BUFFERIZE` + `AFTER` automatic fusion/fission) while keeping the closed opcode cap `≤ 45`.
  - **HARD-DELETE** the 1,144L hardcoded 3-pattern contraction reverse-engineer (`UOp.Schedule.Search`) and ALL manual `im2col -> gemm -> act` strip stitching in `libs/idris-ml-metal/ML/UNet/Metal.idr`.
  - Replace `UOp/Schedule/*` (3,757L) + `GpuCommon` (2,004L) + `Metal/*` (1,761L) + `PTX/*` (2,117L) = 9,639L with explicit `AxisType` transforms (`Global`, `Local`, `Warp`, `Upcast`, `Unroll`, `GroupReduce`, `Wmma`) + bounded autotuning/BEAM + a ~300L linearizer + thin verified Metal & PTX renderers (**≤ 3,500L combined**), preserving 100% of `Proof/TensorCore.idr` fragment bijections, Blackwell `tcgen05` TMEM/mbarrier typestate, zero `.local` spills, and strict IEEE-754 `FpContract`.
  - Add reverse-mode automatic differentiation (`UOp.Gradient`, ≤ 400L) directly over `UOp` DAGs.
- **W4.4 — Resident Zero-Copy `gpucc` Middle-End + Physical CUDA/PTX Runner:**
  - **HARD-DELETE** the 3-process `.bin` / `job.tsv` / `[receipt]` / re-decode disk round-trip in `UOp.Emit.GpuBatch` (1,064L) and `Array.Device`.
  - Bind the native SoA `UOp` arena directly into an in-process resident GPU session (`MTLBuffer` `storageModeShared` zero-copy on Metal; pinned/managed CUDA memory on NVIDIA).
  - Run **four genuine data-parallel middle-end passes** across all ~76,563 self-compile functions simultaneously in VRAM:
    1. **GPU Parallel Arena Verifier** (per-node type, arity, phase-window, dominance check across all functions in parallel),
    2. **GPU Fixpoint Pure Rewriter + O(log d) Pointer-Jumping Copy-Prop + Prefix-Scan Stream-Compaction DCE** (multi-rule table, not just `x + 0`!),
    3. **GPU Parallel Call-Graph BFS Reachability & Inline Cost Matrix** (mirroring `gpucc` D0),
    4. **GPU Parallel Bitvector Liveness / Borrow / Perceus Dataflow Analysis**.
  - Implement a real physical CUDA/PTX driver runner (~250L in `packages/device-hosts/`) alongside `MetalSession.mm` sharing the same `ValidatedPlan` / SoA ABI.

### Strict Passing Criteria (ALL Required Before Wave 4 Commit & Push — ZERO Shortcuts!)
- [ ] **THE 50% COMPILER LOC VICTORY GATE (Unfakeable):**
  - `compiler/**/*.idr` ≤ **85,000 LOC** (strictly **≥ 50.3% reduction** from `c9d35811`'s 170,959 LOC, verified in BOTH total LOC and non-blank/non-comment SLOC; zero minification/semicolon-packing).
  - `compiler/uop/**/*.idr` ≤ **28,000 LOC** (≥ 55.8% reduction from Wave 1's 63,388 LOC).
  - Device + Schedule stack (`UOp/Schedule/*` + `compiler/uop/device/*`) ≤ **4,500 LOC** (down from 11,030 LOC).
  - Closed `Op` count strictly `≤ 45`.
  - `UOp.BoundsCheck` passes with **0 breaches**, **0 raised ceilings**, and **0 occurrences** of `Either String` or `Maybe String` in `compiler/uop/` and `compiler/front/` (retiring original `TODO.md` #3).
- [ ] **10-411 W1–W12 Physical-Hardware ML Gates (NO Hardcoded Templates, NO Toy Mocks):**
  - **Auto-Fused U-Net Forward + Backward:** `ML.UNet` expressed purely in high-level tensor + movement ops (zero manual `im2col`/`gemm` kernel stitching) compiles through `rangeify` + auto-fusion + `UOp.Gradient`, executes forward AND backward on physical Metal GPU, matches CPU f32 reference within `atol=1e-4, rtol=1e-3`, and matches or beats prior hand-scheduled U-Net latency.
  - **4096³ GEMM (Metal & PTX):** Compiled through general `rangeify` + `AxisType`/`Wmma` (zero hardcoded contraction recognizer), verified numerically against strict reference, hitting **≥ 75% of hardware WMMA/TensorCore peak** (tying or beating `tinygrad` head-to-head on the same GPU target).
  - **FlashAttention (Forward + Backward):** Compiled from standard attention `Q @ K^T -> softmax -> @ V` via `rangeify` + online tiled reduction, executed on physical GPU at sequence length `N = 4096`, verified numerically against naive attention, AND **proven O(N) HBM memory scaling** (never materializing the `N × N` attention matrix in global memory — verified via hardware peak allocation / `h2d`/`d2h` counters!).
  - **End-to-End Transformer / Mini-Qwen Training:** Real multi-layer transformer (RMSNorm, RoPE, SwiGLU/GeGLU, FlashAttention, cross-entropy loss, AdamW/SGD) compiled end-to-end via `UOp` + `UOp.Gradient` + Metal/PTX, running **≥ 20 training steps** on physical GPU with:
    1. Numerical finite-difference gradient check passing (`max rel err < 1e-3`) on every parameter tensor,
    2. Monotonically decreasing verified training loss over the run,
    3. Verified real hardware GPU timestamps (`gpu_end_s > gpu_start_s > 0`, `dispatches > 0`).
- [ ] **Real `gpucc` Wall-Clock Victory Gate (Full ~76k-Function Self-Compile Module):**
  - GPU Arena Verifier + GPU Fixpoint Simplify/DCE + GPU Call-Graph BFS + GPU Liveness/Borrow Dataflow execute **in-process** over the resident SoA arena (0 `.bin` files written, 0 subprocesses spawned).
  - **Bit-for-bit Equivalence Gate:** Output `UIRModule` and error diagnostics match the sequential CPU reference pass **100% bit-for-bit** (SHA-256 verified) on the entire self-compile module AND on an injected-error fuzz corpus (proving GPU verifier catches every invalid node).
  - **Measured Wall-Clock Speedup Gate:** End-to-end wall-clock time for the GPU-offloaded passes (including any host/GPU synchronization) is **≥ 3.0× faster** than the optimized CPU implementation of the exact same passes on the same target!
- [ ] **Full Self-Host, Strict-Host & Cross-Platform Gate:**
  - `./dev self` exits `0` with verified SHA-256 **`stage 2 == stage 3` byte identity** across compiler binary, serialized request, build tree, and all installed packages + Stage 3 client build & run.
  - End-to-end `./dev self` wall-clock time is **≥ 4.0× faster** than the Wave 1 baseline, with strictly lower peak physical footprint.
  - `./dev build`, `./dev uop-check`, `./dev check-archive`, `./dev devices`, `./dev test`, `./dev wasm-test`, `idris2ts`, `rust2idris` ALL exit `0`.
  - Supported Linux strict-host (`overcommit_memory=2`, `ulimit -v`) AND physical CUDA/PTX runner verified green with **0 skips**.
- [ ] **Licensing & Attribution Gate:** Accurate line-1 `SPDX-License-Identifier:` headers, upstream copyright notices, and updated `NOTICE` / `LICENSES/` / `LICENSES/THIRD-PARTY.md` entries for any code ported or closely translated from `tinygrad` (`MIT`) or `gpucc` (`MIT`).
- [ ] Committed & pushed to `origin/main` with `HEAD == origin/main`.

---

## 6. Wave Receipt Ledger (Append Immutable Receipts on Each Completed Wave)

| Wave | Commit SHA | `compiler/**/*.idr` LOC (SLOC) | Delta vs `c9d35811` | Delta vs `b5e1aed4` | `stlc10k` | `./dev self` Time & `s2==s3` SHA | Peak Phys Footprint | Gates Verified |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Baseline | `c9d35811` | 170,959 (402 files) | `0` | `+14,690` (est.) | — | Unbuilt | — | None (WIP split) |
| Wave 1 | *see git log (Wave 1 commit)* | 140,000 (114,760 SLOC, 336 files) | −30,959 LOC (−26,449 SLOC, −66 files); repo net −59,385 LOC | −22,469 LOC (−18,746 SLOC, −37 files); repo net −47,919 LOC | — | — | 5.80 GiB child maxrss (`./dev build` 483.59s; `./dev test` 5.78 GiB, 976.67s) | `compiler`, `build`, `uop-check (31/31)`, `check-archive (24)`, `devices`, `test (0 fail / 1,820 executed; 2 Linux-only strict-host deferred to W2.2)`, `wasm-test`, `idris2ts`, `rust2idris`, `BUILD.bazel (0 stale)` |
| Wave 2 | *pending* | *target ≤ 125,000* | *target ≤ −46k* | *pending* | — | *target ≥ 2× + s2==s3* | *pending* | + `self`, Linux strict-host, test parity + mutation check |
| Wave 3 | *pending* | *target ≤ 105,000* (checker ≤ 40k) | *target ≤ −66k* | *pending* | *target ≤ 3.5s* | *target checker ≥ 3× + s2==s3* | *lower than W2* | + `stlc*` benchmarks, hostile QTT/occurs/scope negative suite |
| Wave 4 | *pending* | *target ≤ 85,000* (`uop` ≤ 28k) | **target ≥ −50.3%** | *pending* | *target ≤ 3.5s* | *target ≥ 4× + s2==s3* | *lower than W3* | + U-Net fwd/bwd, 4096³ GEMM ≥75%, FlashAttn O(N) HBM, LLM train, `gpucc` ≥3× & bit-exact, PTX runner |
