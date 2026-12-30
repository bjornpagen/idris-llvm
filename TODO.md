<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# TODO: Remaining Hotz–Brady / `smalltt` / `gpucc` / Bazel+BLAKE3 Total Cutover

This document is the binding engineering contract for the remaining cutover of `idris-llvm` on `main`. Every completed Wave 1 and landed Wave 2 / W3.0 item has been hard-deleted from active checklists and condensed into the Completed Baselines table below. Read the Global Canon and the active section's Mandatory Must-Reads **in full** before editing, and **do NOT** claim a gate passes without raw command output, exit code `0`, wall-clock time, physical memory footprint, SHA-256 receipts, and exact LOC/SLOC deltas recorded in the Wave Receipt Ledger.

---

## 0. Standing Mandates & Anchor Baselines

### Anchor Commits (Report Net Delta Against BOTH on Every Milestone)
- **Immediate cutover baseline:** `c9d358112929305b5b5889338c8b583fc0d437b0`
  - `compiler/**/*.idr`: **402 files, 170,959 LOC / 141,209 SLOC**
  - `runtime/rust/**/*.rs`: **59 files, 13,795 LOC / 11,949 SLOC** (+ external LGPL-3.0 GMP)
  - `tests/`: **5,030 files**
- **Pre-HB2 historical baseline:** `b5e1aed4`
  - `compiler/**/*.idr`: **373 files, 162,469 LOC / 133,506 SLOC**
  - `runtime/rust/**/*.rs`: **59 files, 13,795 LOC / 11,949 SLOC**
  - `tests/`: **5,015 files**

### Completed & Landed Baselines (Hard-Deleted From Active Checklists)
| Milestone | Commit | Verified State Landed on `main` |
| --- | --- | --- |
| **Wave 1** | *git log (Wave 1)* | `CheckedRewrite` hard-deleted; `Idris.Resident` + `tests/checker-resident/` hard-deleted (preserving `Idris.Snapshot`/`CheckedWorld` & `workloads/resident_projection/`); `%macro`/`ElabReflection`/`%transform` kept, top-level `%runElab` refused; `KernelMatrix` blowup fixed; `compiler/**/*.idr` = **336f / 140,000L / 114,760S**; all Wave 1 gates exited `0` (1,820 checks, 0 failures; 2 Linux-only strict-host deferred). |
| **Wave 2 Checkpoint #1** | `ee9a1379` | `idris-llvm-worker.ipkg` hard-deleted (`0` refs); test tree consolidated **5,030 → 1,637 files (−3,393 / −67.4%)**; `12 → 5` `SumRepr` collapse + unboxed `Either Error a` (0 heap cell / 0 `sret`) + `width == 1` forwarding + `width ≤ 4`/`≤ 32B` inline unions; `0`-tagged `2x` `Nat`/`Integer` + inline `sadd/ssub/smul.with.overflow.i64`; **0 GMP symbols** replaced by `1,372L` `0BSD` `asm!` `runtime/rust/numeric/limbs.rs` (7/12 benchmarks tied/faster than GMP) + 4-layer exhaustive `tests/runtime-limbs/exhaustive.rs` & expanded `tests/runtime-bigs/bigs.cc` (passing on both macOS `arm64` and Linux `aarch64` 16K pages with 3/3 `asm!` mutants killed); `UOp.Id` unboxed (`0` `TBig` RC checks); `CertifiedRep` bridge; ONE unified rewrite engine (`2,568L`); `UOp/ExtSym.idr` collapsed (`231L`, `14` kernel `BuiltinSym`s) + Bitcode-first `R2I\x06` FFI (87/87 catalog entries pass `sealProviders normaliseHead`, target-accurate `prim__os`, 0 `prim__*` leftovers); `compiler/**/*.idr` = **329f / 135,002L / 110,796S**; `runtime/rust/**/*.rs` = **48f / 9,173L / 7,989S** (`7,801L` core + `1,372L` `limbs.rs`). Passed `./dev build` (`489.44s`), `./dev uop-check` (`37/37`, 0 breaches), `./dev check-archive` (28 runtimes), `./dev devices`, `runtime-limbs`, `runtime-bigs`, `idris2ts tsc`, `rust2idris cargo test`. |
| **W3.0 + Wave 2/3 Merge** | *HEAD (handoff commit)* | W3.0 licensing (`LICENSES/MIT.txt`, compound SPDX `tools/licenses.sh`, `tests/licenses/witness/runtime/Isc.cc` replacing `Mit.cc`, updated `NOTICE`/`LICENSE`/`LICENSES/THIRD-PARTY.md`/`compiler/checker/LICENSE`), verbatim MIT `bench/elaborator/{stlc,stlc5k,stlc10k,stlc_lessimpl10k}.idr`, 59-verdict `tests/checker-w3-*` hostile soundness suite, `Core/ParallelCheck.idr` relocated to `tools/idris/Core/ParallelCheck.idr` (`0BSD`), Wave 2 `#564` fixes, and Wave 3 checker transplant (`W3.1`–`W3.4c`) merged direct onto `main` — compile-green & full gate verification are Section 2 below. |

### Ratified Scope Decisions (Settled Law — Do Not Re-Litigate)
1. **`CheckedRewrite`:** Hard-deleted permanently.
2. **`Idris.Resident` daemon:** Hard-deleted permanently. Bazel handles incremental compilation.
3. **`packages/idris2ts` and `PTX` (`UOp.Emit.PTX*`):** Keep both, shrink aggressively, back PTX with a real physical CUDA/PTX runner in Wave 4.
4. **GMP:** Hard-deleted (`0` GMP symbols). Overflow limbs live in `0BSD` `runtime/rust/numeric/limbs.rs` backed by the 4-layer exhaustive verification suite (`tests/runtime-limbs/exhaustive.rs` + `tests/runtime-bigs/bigs.cc`). Every `asm!` / SIMD kernel MUST remain verified bit-for-bit against a minimal proven-correct scalar reference with mutant sanity checks on every supported architecture (`aarch64`, `x86_64` incl. `+bmi2,+adx`, `wasm64`).
5. **`fearless_simd`:** Permitted ONLY if a benchmark proves a commensurate speedup over `core::arch` / LLVM autovec.
6. **Extreme Brooks's Limit on proofs:** Dependent types and QTT (`0` erased, `1` linear) make illegal states and transitions unrepresentable — **NEVER** build runtime-checked proof towers, template interpreters, or wrapper proofs echoing runtime checks.
7. **No stringly typing (`UOp.BoundsCheck`):** Ceilings **only ever move down**.
8. **Preserved open semantic debts (retired in Wave 4):** Eliminate all remaining `Either String` / `Maybe String` in `compiler/uop/` and `compiler/front/`, and prove semantic preservation (including eager faults/crashes) and whole-program zero-leak memory accounting on the unified core.

### Global Anti-Cheating Laws (Automatic FAIL If Violated)
1. **No fake LOC cuts:** No comment stripping, blank-line deletion, semicolon-packing, minification, or move credit. Report BOTH total LOC and non-blank/non-comment SLOC, file counts, and exported symbol counts.
2. **No shadow routes or shims:** Delete the replaced representation, producers, consumers, validators, helpers, obsolete proofs, and redundant tests in the **same cut**.
3. **No escape hatches:** Zero new `believe_me`, `assert_total`, `assert_smaller`, `partial` downgrades on `%default total` modules, `Either String` / `Maybe String` regressions, or raised `UOp.BoundsCheck` ceilings.
4. **No weakened or skipped checks:** Never delete, skip, mock, loosen tolerances on, or weaken any check or contract. A `SKIPPED` or `UNSUPPORTED` strict-host or hardware test is a **FAIL**.
5. **No unverified claims:** **Typechecked ≠ Built ≠ Run ≠ Self-Hosted.** Cite exact command, exit code `0`, wall time, physical memory footprint, and commit SHA.
6. **Main-only discipline & privacy:** Work directly on `main`. Zero branches, worktrees, symlinks, or stray files committed. Never write personal hostnames, local filesystem paths, usernames, or private hardware details into committed files or commit messages.

### Licensing & Attribution Law
- Clean-room implementations keep their directory's license (`0BSD` for `compiler/front/`, `compiler/uop/`, `runtime/rust/`, `libs/`; `BSD-3-Clause` for `compiler/checker/`).
- Files porting or closely translating `AndrasKovacs/elaboration-zoo` (`BSD-3-Clause`), `AndrasKovacs/smalltt` (`MIT`), `tinygrad/tinygrad` (`MIT`), or `kklemon/gpucc` (`MIT`) — plus verbatim `bench/elaborator/` (`MIT`) — **MUST** preserve line-1 `SPDX-License-Identifier:`, upstream copyright notices, `LICENSE` / `LICENSES/`, `NOTICE`, and `LICENSES/THIRD-PARTY.md`.

---

## 1. Mandatory Global Must-Read Canon

- **Repository:** `AGENTS.md`, `ARCHITECTURE.md`, `.claude/skills/representation-first/SKILL.md`, `.claude/skills/testing-by-search/SKILL.md`, `compiler/uop/checks/UOp/BoundsCheck.idr`.
- **External Primary Sources:**
  - Brady (2021), *Idris 2: Quantitative Type Theory in Practice* (`https://arxiv.org/abs/2104.00480`).
  - Brady, McBride & McKinna (2003), *Inductive Families Need Not Store Their Indices*.
  - Theocharis & Brady (2025), *Custom Representations of Inductive Families* (`https://arxiv.org/abs/2505.21225`).
  - Theocharis & Brady (2026), *Type Theory with Erasure* (`https://arxiv.org/abs/2605.00655`).
  - Hotz, CMU 10-411 *Compilers for Machine Learning* (`https://10-411.com`, Weeks 1–12).
  - `tinygrad` (`uop/ops.py`, `uop/symbolic.py`, `schedule/rangeify.py`, `gradient.py`, `codegen/opt/{heuristic,search}.py`, `codegen/linearize.py`, `renderer/{cstyle,ptx,llvmir}.py`).
  - `AndrasKovacs/elaboration-zoo` (`01`–`06`, `05-pruning`, `GluedEval`) & `AndrasKovacs/smalltt` (`MetaEntry`, `Ix`/`Lvl`, fused 1-pass `rename`, `VGlue`, `approxConv`, `stlc*` benchmarks).
  - `kklemon/gpucc` (Architecture D resident-VRAM SoA compilation).
  - Reinking et al. (PLDI 2021, *Perceus*); Lorenzen & Leijen (PLDI 2023, *TRMC*); Lee, Jones & Ben-Amram (POPL 2001, *SCT*).

---

## 2. IMMEDIATE CLOSEOUT — Drive Merged Wave 2 + Wave 3 Green & Close All Wave 2 Gates

### Known Integration Follow-Ups on `main` (Verify First)
1. **Cross-repo Wave 3 checker callers (if not already landed in the handoff commit):**
   - `compiler/checker/src/Core/Context.idr`: ensure `setMetaRigCtxt` exists alongside `setMetaInvertibleCtxt` (used by `TTImp/Elab/ImplicitBind.idr:311`).
   - `compiler/checker/src/Libraries/Data/VarSet/Core.idr:23,31`: update `MkVar {varIdx} _` if `Core/Covered.idr` is retained.
   - `compiler/checker/src/Idris/Snapshot.idr:343-351` (`reportGoals`), `compiler/checker/src/Idris/Elab/Interface.idr:152`, and `compiler/front/src/Front/Lower*.idr` W3 caller sites.
   - Any remaining incomplete piece of `W3.1a/b` (`Core/Meta/{Store,Undo,Frontier}.idr`, `Core/Context*`, `Core/TTC.idr`, `Core/Trace.idr`, `Libraries/Data/NatSet.idr`, `idris-llvm-checker.ipkg`), `W3.2a/b` / `W3.3b` (`Core/Unify.idr`, `Core/UnifyState.idr`, `Core/LinearCheck.idr`), or `Bucket 5` (`limbs.rs` `#[inline(never)]` + `crash-library-at-caller` col `25`/`32`).
2. **Three non-`libs/idris-array/` one-liners from Bucket 6:**
   - `compiler/uop/pipeline/UOp/Pass/Layout/Representation.idr:30-33`: restore `[<n] => case checkIndex n k of Just i => index1 rows i; Nothing => SM.lookup k other` (only `Ext1` match in `compiler/`).
   - `tests/packet-boundary/A/src/Sequence.idr:60-64`: fix `MkPacketRep` `toRep`/`fromTo` `{0 k : Nat}` constraint after inductive `Extents` restore.
   - `compiler/front/src/Front/Lower/SumType.idr:997`: fix `dependent field in constructor Prelude.Basics.(::)` hit by `tests/traversal-at-a-monoid-indexed-by-a-runtime-value`.
3. **Verify all 6 prior `./dev test` buckets resolved:**
   - Bucket 1: LLVM 24 GEP `emitBigIntConst` + `RtStrScalarAt` / `RtExit` / `RtBigCmp` / 7 slow big ops (`34` tests).
   - Bucket 2: `SmallNat` Gate 4 `promoteSelfBigLoopST` + `fitsI64Bounds` + `CastBitcast` + `pruneFix` + `rNonBig` (`31` tests).
   - Bucket 3: `UOp/Arena/Typing.idr` `checkPrefixes` (`Buffer`/`Shard`, `6` tests + `idris2ts{,-browser}`).
   - Bucket 4: `UOp/Rust.idr` `MatchCpuProfile` cross-target `--emit=llvm` (`builder-across-framed-calls`).
   - Bucket 5: `limbs.rs`/`big.rs` `#[inline(never)]` fixing `integer-bits` 64B `RawVecInner::reserve` stack limit + `crash-library-at-caller` col `25`/`32`.
   - Bucket 6: `libs/idris-array/` inductive `Extents`/`Index` (`38` tests).
4. **Emit side-cleanup (optional, low priority):** Verify `emitBigIntConst` handles `CBig >= 2^62` in both instruction and static-global contexts across `arm64`, `x86_64`, and `wasm64`.

### Hard Exit Gates for Section 2 (ALL Required)
- [ ] `compiler/checker/idris-llvm-checker.ipkg` and full `./dev build` exit `0`.
- [ ] `./dev uop-check` exits `0` (**0 breaches**, **0 raised ceilings**).
- [ ] `./dev check-archive` exits `0` (all runtimes).
- [ ] `./dev devices` exits `0`.
- [ ] `./dev test` exits `0` (**100% pass**, checked + release runtimes, 0 unexpected failures/unsupported/timeouts, including `runtime-limbs/builtin` exhaustive + expanded `runtime-bigs/builtin`).
- [ ] `./dev wasm-test` exits `0`.
- [ ] `tsc -p packages/idris2ts/tsconfig.json --noEmit` exits `0`.
- [ ] `cargo test --workspace --offline` in `packages/rust2idris` exits `0`.
- [ ] `sh tools/licenses.sh`, `sh tests/licenses/run`, and `BUILD.bazel` audit (0 stale/missing paths) ALL exit `0`.
- [ ] **7/7 W2.5/W2.6 LLVM IR Receipts PASS** (re-verify Gate 4: `sumTo (length s) 0` & `finLoop` emit `0` `emitOnHeapBig` / RC / tag checks inside the loop; `0` GMP symbols; `0` `prim__*` leftovers; target-accurate `prim__os`).
- [ ] **5-Defect Mutation Proof PASS:** Sequentially inject & confirm the consolidated suite catches (1) wrong exit code, (2) wrong arithmetic width, (3) missing drop, (4) uniqueness violation, (5) Wasm import leak; cleanly revert (`0`-byte `git diff`) and re-verify `5/5` PASS.
- [ ] **`./dev self` Byte-Identity & Speedup Receipt:** Uncontended `./dev self` exits `0` with recorded SHA-256 **`stage 2 == stage 3` exact byte identity** across (a) native `idris-llvm` executable, (b) serialized `.uirm`/request, (c) compiler build tree, (d) every installed package `.ttc`/archive artifact, and (e) Stage 3 fresh client compile & run (`rc=0`, verified stdout). Speedup **≥ 2.0×** vs Wave 1 baseline with `0` unchanged-body `Inline` `linkProgram` re-scans.
- [ ] **Real 64-Bit Linux Strict-Host Receipt:** Raw log with `sysctl vm.overcommit_memory = 2`, active `ulimit -v`, cgroup `64 MiB`, all 18/19 exit-table cases passing (**0 failed / 0 skipped / 0 unsupported**), plus `tests/runtime-limbs/exhaustive.rs` + 3/3 mutants on Linux `aarch64` (already passed once on `ee9a1379`; re-verify final SHA) **and** Linux `x86_64` (`-C target-feature=+bmi2,+adx` and baseline).
- [ ] Committed & pushed to `origin/main` (`HEAD == origin/main`).

---

## 3. WAVE 3 — Finish `elaboration-zoo` / `smalltt` Performance, Soundness & `≤ 40k` Checker Shrink

### Remaining Work
- **W3.5 Structural Shrink to `≤ 40,000 LOC` (`compiler/checker/**/*.idr`, incl. `known/`):**
  - Absorb `Idris/REPL/{Opts,Common}.idr` (`-2f, -230L` in `checker`, stripping `139` dead `import Idris.REPL.*` + `{auto o : Ref ROpts REPLOpts}` lines across 30 checker files + `Front/Main.idr` + `UOp/Schedule/Contraction.idr`).
  - Cull 0-caller dead modules (`Core/CompileExpr.idr`, `Core/Options/Log.idr`, dead `Core/Directory.idr` defs).
  - `knowngen` O(1) vector projection (`~-950L` across `Known`/`Reserved`/`Pragma`).
  - Unindexed `Core/TT/Stored` + combinator `TTC`/`Binary` codecs (`~-2,073L`).
  - Remove dead `RunTime` phase in `CaseBuilder` (`~-641L`).
  - Merge 16 0-external-caller `TTImp` satellites (`ElabCtx`/`ElabRefs`, `~-3,654L`) and 15 0-external-caller `Libraries/*` + `Algebra/*` satellites (keeping all 10 `Front`-imported `Libraries.*` modules intact).
- **Soundness Fixture & Bug Fixes:**
  - Fix `#13 qtt-0-auto-search-erased-ok` syntax typo (`{0 auto w : Witness}` → `{auto 0 w : Witness}`).
  - Verify `#12 qtt-0-leak-via-auto-search` is **refused** (closed by `AutoSearch.localCandidates` multiplicity check + W3.2a `admitAndCommit`).
  - Verify `#7 qtt-1-consistent-case-ok` is **accepted** (`False => S (consume tok)` inside `case id b`).
  - Align the 8 diagnostic-substring expectations (`#3`, `#15`, `#16`, `#20`, `#27`, `#33`, `occurs-escape-refused`, `elab-op-refused`) without weakening any refusal.

### Strict Passing Criteria (ALL Required Before Wave 3 Commit & Push)
- [ ] **Kovács `bench/elaborator/` Suite (`rc=0` on all 4):**
  - `stlc.idr` **≤ 0.15s** (stock Idris 2: `1.18s`; Wave 2 baseline: `1.70s` `rc=3`).
  - `stlc5k.idr` **≤ 1.50s** (stock: `43.70s`; Wave 2 baseline: `38.60s` `rc=3`).
  - `stlc10k.idr` **≤ 3.50s** (stock: `129.64s`; Wave 2 baseline: `>60s` timeout).
  - `stlc_lessimpl10k.idr` **≤ 2.50s** (stock: `52.03s`; Wave 2 baseline: `48.55s` `rc=3`).
  - **Scaling law:** `t(stlc10k) / t(stlc5k) ≤ 2.4`.
- [ ] **59-Verdict Hostile Soundness Suite (`tests/checker-w3-*`):** **59/59** exact match (38 hostile negatives refused with exact typed error + 21 positive twins accepted & executed) + 5-mutant check catching regressions.
- [ ] **Stage 2 Checker Speed & Memory:** Full Stage 2 typecheck of `idris-llvm-checker` **≥ 3.0× faster** than Wave 2 baseline, strictly lower peak physical memory footprint.
- [ ] **LOC Gate:** `compiler/checker/**/*.idr` **≤ 40,000 LOC** (both total LOC and SLOC, vs Wave 2 `56,451L`); `compiler/**/*.idr` **≤ 105,000 LOC**.
- [ ] **Zero-Regression Gates:** `./dev self` (`stage 2 == stage 3`), `./dev build`, `./dev uop-check`, `./dev check-archive`, `./dev devices`, `./dev test`, `./dev wasm-test`, `sh tools/licenses.sh` ALL exit `0`.
- [ ] Committed & pushed to `origin/main` (`HEAD == origin/main`).

---

## 4. WAVE 4 — Hotz 10-411 / `tinygrad` Single-UOp Collapse + ML Compiler + Resident `gpucc` + All-In Bazel & BLAKE3 Unification

### Objective
Collapse `compiler/uop/` to **≤ 28,000 LOC** around ONE flat SoA `UOp` IR + ONE declarative `PatternMatcher`/`GraphRewrite` engine, complete Hotz 10-411 Weeks 6–12 (`rangeify`, auto-fusion, `AxisType`/BEAM, `UOp.Gradient`, FlashAttention, end-to-end LLM training on physical Metal & PTX), upgrade `GpuBatch` to a resident zero-copy `gpucc` GPU middle-end (`≥ 3×` CPU, bit-exact), **and execute W4.5 All-In Bazel + BLAKE3 Single-Graph Unification**.

### Exact Cutovers
- **W4.1 — Single Canonical Flat SoA `UOp` IR:** Delete `UOp.Typed` duplicate AST and all per-pass proof-wrapper towers that echo runtime checks (strict Brooks's Limit). Unify on ONE flat dense SoA `UOp` arena with ONE fast verifier and ONE incremental body verifier. Retire **all** remaining `Either String` / `Maybe String` in `compiler/uop/` and `compiler/front/`. Retain load-bearing proofs (wire completeness, Perceus/reuse/frame credit arithmetic, TensorCore fragment bijections, producer-to-emitter authorization, rewrite soundness incl. eager faults).
- **W4.2 — Unified `PatternMatcher` + `GraphRewrite` + `Symbolic` Engine (10-411 W1–W5):** Finish collapsing any remaining imperative simplification/folding/transition/DCE/array-fuse walkers into ONE hash-consed declarative `PatternMatcher` + bottom-up `graphRewrite` + `vmin`/`vmax` divmod symbolic algebra preserving eager fault semantics.
- **W4.3 — Full 10-411 W6–W12 ML Stack Inside `UOp`:** Add the 6 movement ops (`Reshape`, `Expand`, `Permute`, `Pad`, `Shrink`, `Flip`) + `rangeify` (`RANGE`, `BUFFERIZE`, `AFTER`) keeping closed opcode cap `≤ 45`. Hard-delete `UOp.Schedule.Search` (1,144L hardcoded contraction reverse-engineer) and manual `im2col`/`gemm` stitching in `libs/idris-ml-metal/ML/UNet/Metal.idr`. Replace `UOp/Schedule/*` + `GpuCommon` + `Metal/*` + `PTX/*` with explicit `AxisType` transforms + bounded BEAM autotuning + ~300L linearizer + thin verified Metal & PTX renderers (**≤ 4,500L** combined with device stack). Add `UOp.Gradient` (≤ 400L) reverse-mode autodiff over `UOp` DAGs.
- **W4.4 — Resident Zero-Copy `gpucc` Middle-End + Physical CUDA/PTX Runner:** Hard-delete the 3-process `.bin`/`job.tsv`/`[receipt]` disk round-trip in `UOp.Emit.GpuBatch` and `Array.Device`. Bind the native SoA `UOp` arena zero-copy (`MTLBuffer` `storageModeShared` / pinned CUDA memory) and run 4 data-parallel passes in VRAM across all ~76k self-compile functions: (1) parallel arena verifier, (2) fixpoint pure rewriter + O(log d) pointer-jumping copy-prop + prefix-scan stream-compaction DCE, (3) parallel call-graph BFS & inline cost matrix, (4) parallel bitvector liveness/borrow/Perceus dataflow. Add physical CUDA/PTX driver runner (~250L in `packages/device-hosts/`).
- **W4.5 — All-In Bazel + BLAKE3 Single-Graph Unification (NEW):**
  1. **Single canonical build graph:** Make `BUILD.bazel` the **sole** repo build graph. Delete all internal `*.ipkg` files, compiler-side `Idris.Package.*` planner/installer code, and duplicate `tools/idris/{Packages,SelfPlan}.idr` graphs. Auto-generate per-module Bazel targets via `idris-llvm --emit-bazel` (zero manual per-file boilerplate). Synthesize a throwaway `.ipkg` inside `bazel-bin` **only** in `bazel/idris.bzl` for the legacy Stage 0 stock-`idris2` seed. Preserve standalone zero-config `idris-llvm Main.idr -o main` for end users (and keep external `.ipkg` conversion outside the compiler core if ever needed).
  2. **Three-tier Bazel early-cutoff compilation:**
     - `idris_check` (per-module): emits canonical **`.tti`** (public signatures + `public export` defs only, stripped of comments, spans, and `private`/`export` bodies) + `.ttc` body. Downstream modules depend on `.tti`, not `.ttc` — editing a comment or private/abstract body hits **100% Bazel early cutoff** (zero downstream re-typechecks).
     - `idris_lower` / `idris_emit` (per-CGU): emits ThinLTO `.bc` keyed by stable content-addressed symbol/CGU IDs.
     - `idris_link`: links cached `.bc` + `idris_rt.thin.o` + `libidris_rt.a` via ThinLTO + LLD.
  3. **Replace `Hash.KT128` (K12) with BLAKE3 end-to-end:** Replace K12 in `libs/idris-hash` with **BLAKE3** (`1 KiB` chunks, 7-round `u32` ARX, native `derive_key` + XOF, SIMD-friendly on NEON/AVX2/Wasm) matching Bazel's `--digest_function=blake3` (no forked Bazel wire protocol!). Use BLAKE3 across `.tti` interface digests, `Core.Identity.ttcVersion`, `.ttc`/`.uirm` receipts, and **BLAKE3-stable content-addressed symbol/CGU IDs** `hash(module, qualName, specKey)` (eliminating sequential `f0..fN` renumbering so unchanged CGU `.bc` files cache-hit across edits).

### Strict Passing Criteria (ALL Required Before Wave 4 Commit & Push)
- [ ] **50% Compiler LOC Victory Gate:** `compiler/**/*.idr` **≤ 85,000 LOC** (≥ 50.3% reduction vs `c9d35811`, verified in both LOC and SLOC); `compiler/uop/**/*.idr` **≤ 28,000 LOC**; `UOp/Schedule/*` + `compiler/uop/device/*` **≤ 4,500 LOC**; closed `Op` count **≤ 45**; `UOp.BoundsCheck` 0 breaches, 0 raised ceilings, **0** `Either String` / `Maybe String` in `compiler/uop/` and `compiler/front/`.
- [ ] **10-411 W1–W12 Physical-Hardware ML Gates:**
  - Auto-fused `ML.UNet` forward + backward on physical Metal (`atol=1e-4, rtol=1e-3` vs CPU f32, no manual `im2col`/`gemm` stitching, matches/beats prior latency).
  - 4096³ GEMM (Metal & PTX) via general `rangeify` + `AxisType`/`Wmma`, **≥ 75% hardware peak**.
  - FlashAttention (`N = 4096`, fwd + bwd) via `rangeify` + online tiled reduction, **proven O(N) HBM scaling**.
  - Multi-layer Transformer / Mini-Qwen training (`≥ 20` steps on physical GPU, finite-diff grad check `< 1e-3`, monotonically decreasing loss, verified real GPU timestamps `gpu_end_s > gpu_start_s > 0`).
- [ ] **Resident `gpucc` Wall-Clock Victory Gate:** In-process zero-copy (0 `.bin` files, 0 subprocesses), **100% bit-for-bit SHA-256 parity** with CPU reference (including error-injection fuzz corpus), **≥ 3.0× faster** wall-clock than optimized CPU reference on the full ~76k-function self-compile module.
- [ ] **W4.5 All-In Bazel + BLAKE3 Gate:**
  - `0` internal `*.ipkg` files committed under `compiler/` or `libs/`; `0` `Idris.Package.*` in compiler core; standalone `idris-llvm Main.idr -o main` verified working.
  - Private/abstract body edit in a mid-graph module triggers **0 downstream `idris_check` reruns** under Bazel (verified with `--explain` / execution log) and hits cached `.bc` for unchanged CGUs via BLAKE3-stable symbol IDs.
  - `Hash.BLAKE3` replaces `Hash.KT128` (`0` leftover `KT128` refs), matching Bazel `--digest_function=blake3` with test vectors + Wasm64 + NEON/scalar parity.
- [ ] **Full Self-Host, Strict-Host & Cross-Platform Gate:** `./dev self` (or Bazel `self_host_parity_gate`) `stage 2 == stage 3` SHA-256 **≥ 4.0× faster** than Wave 1 baseline; all local gates + Linux strict-host + physical CUDA/PTX runner pass with **0 skips**; accurate SPDX/NOTICE/`THIRD-PARTY.md` for any `tinygrad`/`gpucc` (`MIT`) derived code; committed & pushed (`HEAD == origin/main`).

---

## 5. Wave Receipt Ledger

| Wave | Commit SHA | `compiler/**/*.idr` LOC (SLOC) | Delta vs `c9d35811` | Delta vs `b5e1aed4` | `runtime/rust/**/*.rs` | `tests/` Files | `stlc10k` | `./dev self` & `s2==s3` | Gates Verified |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Baseline | `c9d35811` | 170,959 (141,209S, 402f) | `0` | `+8,490L` | 13,795L (59f, +GMP) | 5,030 | — | Unbuilt | None |
| Wave 1 | *git log* | 140,000 (114,760S, 336f) | −30,959L (−26,449S, −66f) | −22,469L (−18,746S, −37f) | 9,991L | 5,017 | — | — | `compiler`, `build`, `uop-check (31/31)`, `check-archive (24)`, `devices`, `test (1,820/0 fail)`, `wasm-test`, `idris2ts`, `rust2idris`, `BUILD.bazel` |
| W2 Ckpt #1 | `ee9a1379` | 135,002 (110,796S, 329f) | −35,957L (−30,413S, −73f) | −27,467L (−22,710S, −44f) | 9,173L (7,801 core + 1,372 `limbs.rs`, **0 GMP**) | 1,637 (−3,393f) | `>60s` timeout (baseline) | Pre-self | `build (489s)`, `uop-check (37/37)`, `check-archive (28)`, `devices`, `runtime-limbs` (macOS+Linux `aarch64` + 3/3 mutants), `runtime-bigs`; Gate 5 buckets fixed in next commit |
| W2+W3 Handoff | *see HEAD* | *re-measure post-compile* | *re-measure* | *re-measure* | *re-measure* | *incl. `checker-w3-*`* | *target ≤ 3.5s* | *pending* | W3.0 licenses/benches/hostile suite, `ParallelCheck` moved, W2 `#564` fixes, W3.1–W3.4c merged direct on `main` |
| Wave 3 Final | *pending* | *target ≤ 105,000* (checker ≤ 40k) | *target ≤ −66k* | *pending* | — | — | *≤ 3.5s* | *checker ≥ 3× + s2==s3* | + 4 `stlc*` (`t10k/t5k ≤ 2.4`), 59/59 hostile soundness + 5 mutants |
| Wave 4 Final | *pending* | *target ≤ 85,000* (`uop` ≤ 28k) | **≥ −50.3%** | *pending* | — | — | *≤ 3.5s* | *≥ 4× + s2==s3* | + U-Net, 4096³ GEMM ≥75%, FlashAttn O(N), LLM train, `gpucc` ≥3×, PTX runner, **W4.5 Bazel+BLAKE3** |
