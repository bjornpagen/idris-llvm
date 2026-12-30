<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# TODO: Self-Contained Cutover Contract — Compile-Green, Wave 3, and Wave 4 (`gpucc` + Bazel/BLAKE3)

This document stands completely alone. Every completed Wave 1 item and landed Wave 2 / W3.0 milestone has been hard-deleted from active checklists and condensed into Section 0. Read the Global Canon (Section 1) and the active section's file:line tables **in full** before editing. **Do NOT** claim any gate passes without raw command output, exit code `0`, wall-clock time, physical memory footprint, SHA-256 receipts, and exact LOC/SLOC deltas recorded in the Wave Receipt Ledger (Section 5).

---

## 0. Standing Mandates, Completed Baselines & Anchor Commits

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
| Milestone | Commit | Verified State on `main` |
| --- | --- | --- |
| **Wave 1** | *git log (Wave 1)* | `CheckedRewrite` hard-deleted; `Idris.Resident` + `tests/checker-resident/` hard-deleted (preserving `Idris.Snapshot`/`CheckedWorld` and `workloads/resident_projection/`); `%macro`/`ElabReflection`/`%transform` kept, top-level `%runElab` refused; `KernelMatrix` blowup fixed; `compiler/**/*.idr` = **336f / 140,000L / 114,760S**; all Wave 1 gates exited `0` (1,820 checks, 0 failures; 2 Linux-only strict-host deferred). |
| **Wave 2 Ckpt #1** | `ee9a1379` | `idris-llvm-worker.ipkg` hard-deleted (`0` refs); test tree consolidated **5,030 → 1,637 files (−3,393 / −67.4%)**; `12 → 5` `SumRepr` collapse + unboxed `Either Error a` (0 heap cell / 0 `sret`) + `width == 1` forwarding + `width ≤ 4` / `≤ 32B` inline unions; `0`-tagged `2x` `Nat`/`Integer` + inline `sadd/ssub/smul.with.overflow.i64`; **0 GMP symbols** replaced by `1,372L` `0BSD` `asm!` `runtime/rust/numeric/limbs.rs` (7/12 benchmarks tied/faster than GMP) + 4-layer `tests/runtime-limbs/exhaustive.rs` & expanded `tests/runtime-bigs/bigs.cc` (verified on arm64 Darwin and aarch64 Linux 16 KiB pages, 3/3 `asm!` mutants killed `rc=101`); `UOp.Id` unboxed (`0` `TBig` RC checks); `CertifiedRep` bridge; ONE unified rewrite engine (`UOp/Pass/Rewrite/Engine.idr`); `UOp/ExtSym.idr` collapsed (`231L`, `14` kernel `BuiltinSym`s) + Bitcode-first `R2I\x06` FFI (87/87 catalog entries pass `sealProviders normaliseHead`, target-accurate `prim__os`, 0 `prim__*` leftovers); `compiler/**/*.idr` = **329f / 135,002L / 110,796S**; `runtime/rust/**/*.rs` = **48f / 9,173L / 7,989S** (`7,801L` core + `1,372L` `limbs.rs`). Passed `./dev build` (`489.44s`), `./dev uop-check` (`37/37`, 0 breaches), `./dev check-archive` (28 runtimes), `./dev devices`, `runtime-limbs`, `runtime-bigs`, `idris2ts tsc`, `rust2idris cargo test`. |
| **W2 Fixes + W3 Merge** | `0311c67a` | Landed W3.0 licensing (`LICENSES/MIT.txt`, compound SPDX `tools/licenses.sh`, `tests/licenses/witness/runtime/Isc.cc` replacing `Mit.cc`, updated `NOTICE`/`LICENSE`/`LICENSES/THIRD-PARTY.md`/`compiler/checker/LICENSE`), verbatim MIT `bench/elaborator/{stlc,stlc5k,stlc10k,stlc_lessimpl10k}.idr`, 59-verdict `tests/checker-w3-*` hostile soundness suite, `Core/ParallelCheck.idr` relocated to `tools/idris/Core/ParallelCheck.idr` (`0BSD`), `idris-llvm-checker.ipkg` bijection (`declared=162/162`), `sh tools/licenses.sh` (`rc=0`); landed Wave 2 test-bucket fixes (LLVM 24 GEP `emitBigIntConst` + `RtStrScalarAt`/`RtExit`/`RtBigCmp`/7 slow big ops, `SmallNat` Gate 4 `promoteSelfBigLoopST` + `fitsI64Bounds` + `CastBitcast` + `pruneFix` + `rNonBig`, `UOp/Arena/Typing.idr` `checkPrefixes`, `UOp/Rust.idr` `MatchCpuProfile`, `runtime/rust/numeric/bitwise.rs` `idris_rt_big_{and,or,xor}_slow` fixing `integer-bits`, `libs/idris-array/` inductive `Extents`/`Index` `−374L` + `Array/World.idr` `readDef`, `Layout/Representation.idr:30-33`); merged Wave 3 checker transplant (`Core/Meta/{Store,Undo,Frontier}.idr`, `Core/NbE.idr`, `Core/Context*`, `Core/TTC.idr`, `Core/Trace.idr`, `Libraries/Data/NatSet.idr`, `Core/TT/*`, `Core/Env.idr`, `Core/Evaluation.idr`, `Core/Value.idr`, `Core/Normalise/*`, `Core/Unify*`, `Core/LinearCheck.idr`, 19 `TTImp/Elab*`, `Core/AutoSearch.idr`, `Core/Case/*`, `Core/Binary.idr`, `Idris/ProcessIdr.idr`). `compiler/**/*.idr` = **332f / 135,676L / 112,872S** (`checker` **164f / 56,829L / 45,573S**); `runtime/rust/**/*.rs` = **48f / 9,194L / 8,007S**. **Not yet compiled end-to-end — Section 2 drives it green.** |
| **Evergreen README** | `74cd03a5` | `README.md` rewritten as an evergreen architectural overview (zero roadmap, zero GMP, zero temporary status language). |

### Ratified Scope Decisions (Settled Law — Do Not Re-Litigate)
1. **`CheckedRewrite`:** Hard-deleted permanently.
2. **`Idris.Resident` daemon:** Hard-deleted permanently. Bazel handles incremental compilation.
3. **`packages/idris2ts` and `PTX` (`UOp.Emit.PTX*`):** Keep both, shrink aggressively, back PTX with a real physical CUDA/PTX runner in Wave 4.
4. **GMP:** Hard-deleted (`0` GMP symbols). Overflow limbs live in `0BSD` `runtime/rust/numeric/limbs.rs`, verified bit-for-bit against a minimal scalar reference via `tests/runtime-limbs/exhaustive.rs` + `tests/runtime-bigs/bigs.cc` with mutant sanity checks on every supported architecture (`aarch64`, `x86_64` incl. `+bmi2,+adx`, `wasm64`).
5. **`fearless_simd`:** Permitted ONLY if a benchmark proves a commensurate speedup over `core::arch` / LLVM autovec.
6. **Extreme Brooks's Limit on proofs:** Dependent types and QTT (`0` erased, `1` linear) make illegal states and transitions unrepresentable — **NEVER** build runtime-checked proof towers, template interpreters, or wrapper proofs echoing runtime checks.
7. **No stringly typing (`UOp.BoundsCheck`):** Ceilings **only ever move down**.
8. **Preserved open semantic debts (retired in Wave 4):** Eliminate all remaining `Either String` / `Maybe String` in `compiler/uop/` and `compiler/front/`, and prove semantic preservation (including eager faults/crashes) and whole-program zero-leak memory accounting on the unified core.

### Global Anti-Cheating Laws (Automatic FAIL If Violated)
1. **No fake LOC cuts:** No comment stripping, blank-line deletion, semicolon-packing, minification, or move credit. Always report BOTH total LOC and non-blank/non-comment SLOC, file counts, and exported symbol counts.
2. **No shadow routes or shims:** Delete replaced representations, producers, consumers, validators, helpers, obsolete proofs, and redundant tests in the **same cut**.
3. **No escape hatches:** Zero new `believe_me`, `assert_total`, `assert_smaller`, `partial` downgrades on `%default total` modules, `Either String` / `Maybe String` regressions, or raised `UOp.BoundsCheck` ceilings.
4. **No weakened or skipped checks:** Never delete, skip, mock, loosen tolerances on, or weaken any check or contract. A `SKIPPED` or `UNSUPPORTED` strict-host or hardware test is a **FAIL**.
5. **No unverified claims:** **Typechecked ≠ Built ≠ Run ≠ Self-Hosted.** Cite exact command, exit code `0`, wall time, physical memory footprint, and commit SHA.
6. **Main-only discipline & privacy:** Work directly on `main`. Zero branches, worktrees, symlinks, or stray files committed. Never write personal hostnames, local filesystem paths, usernames, or private hardware details into committed files or commit messages.

### Licensing & Attribution Law
- Clean-room implementations keep their directory's license (`0BSD` for `compiler/front/`, `compiler/uop/`, `runtime/rust/`, `libs/`; `BSD-3-Clause` for `compiler/checker/`).
- Files porting or closely translating `AndrasKovacs/elaboration-zoo` (`BSD-3-Clause`), `AndrasKovacs/smalltt` (`MIT`), `tinygrad/tinygrad` (`MIT`), or `kklemon/gpucc` (`MIT`) — plus verbatim `bench/elaborator/` (`MIT`) — **MUST** preserve line-1 `SPDX-License-Identifier:`, upstream copyright notices, `LICENSE` / `LICENSES/`, `NOTICE`, and `LICENSES/THIRD-PARTY.md`.

---

## 1. Mandatory Global Must-Read Canon

### Repository Canon
- `AGENTS.md` — binding compiler invariants, language semantics, eager evaluation, totality/erased-premise rules, toolchain pins, static linking, Rust FFI boundary.
- `ARCHITECTURE.md` — UOp execution contract, pure vs statement roles, demand/guard rules, Perceus/reuse/frame stack contracts, proved-vs-assumed boundary.
- `.claude/skills/representation-first/SKILL.md` — type-driven Idris 2, QTT, Brooks's Limit, eliminating boolean blindness.
- `.claude/skills/testing-by-search/SKILL.md` — contract-only assertions, independent judges, mutation-resilient tests.
- `compiler/uop/checks/UOp/BoundsCheck.idr` — mechanical token ceilings and banned-pattern checker.

### External Primary Sources
1. **Edwin Brady (2021)** — *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021 (`https://arxiv.org/abs/2104.00480`).
2. **Edwin Brady, Conor McBride & James McKinna (2003)** — *Inductive Families Need Not Store Their Indices*, TYPES 2003.
3. **Constantine Theocharis & Edwin Brady (2025)** — *Custom Representations of Inductive Families*, TFP 2025 (`https://arxiv.org/abs/2505.21225`).
4. **Constantine Theocharis & Edwin Brady (2026)** — *Type Theory with Erasure*, FSCD 2026 (`https://arxiv.org/abs/2605.00655`).
5. **George Hotz — CMU 10-411: Compilers for Machine Learning** (`https://10-411.com`, Weeks 1–12: UOps/hash-consed `.uir` → shapes/`AFTER` → loops/intervals → symbolic CAS → movement ops/`rangeify` → fusion/fission → GPU memory hierarchies/`AxisType`/Tensor Cores → autodiff → FlashAttention → LLM training).
6. **`tinygrad`** (`https://github.com/tinygrad/tinygrad`): `uop/ops.py`, `uop/symbolic.py`, `schedule/rangeify.py`, `gradient.py`, `codegen/opt/{heuristic,search,postrange}.py`, `codegen/linearize.py`, `renderer/{cstyle,ptx,llvmir}.py`.
7. **András Kovács — `elaboration-zoo` & `smalltt`**:
   - `https://github.com/AndrasKovacs/elaboration-zoo` (`01-eval-closures-debruijn`–`06-first-class-poly`, especially `05-pruning`, `GluedEval`).
   - `https://github.com/AndrasKovacs/smalltt` (flat mutable `MetaEntry`, `Ix`/`Lvl`, fused 1-pass `rename`, `VGlue`, `approxConv`, `benchmarks/{stlc,stlc5k,stlc10k,stlcLessImpl10k}`).
8. **`kklemon/gpucc`** (`https://github.com/kklemon/gpucc`): `src/gpu_lexer.cuh`, `src/gpu_struct_index.cuh`, `src/gpu_decl_pass.cuh`, `src/gpu_func_codegen.cuh`.
9. **Memory & Termination:** Reinking et al. (PLDI 2021, *Perceus*); Lorenzen & Leijen (PLDI 2023, *TRMC*); Lee, Jones & Ben-Amram (POPL 2001, *SCT*).
10. **Build, Hashing & LTO (Wave 4.5):**
    - **BLAKE3 specification & design:** `https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf` and `https://github.com/BLAKE3-team/BLAKE3` (`1 KiB` chunks, 7-round `u32` ARX, `derive_key` domain separation, XOF).
    - **Bazel digest & early-cutoff model:** `https://bazel.build/reference/command-line-reference#flag--digest_function` (`--digest_function=blake3`); interface-jar early cutoff pattern (`https://bazel.build/versions/master/docs/be/java.html#java_library` / Rust `.rmeta` pipelined compilation).
    - **LLVM ThinLTO:** `https://clang.llvm.org/docs/ThinLTO.html`.

---

## 2. IMMEDIATE CLOSEOUT — Drive Merged Wave 2 + Wave 3 Green & Pass All Wave 2 Gates

### 2.1 Exact Remaining Wave 3 Integration Callers (Complete File:Line Table)

Compile `compiler/checker/idris-llvm-checker.ipkg` first (with stock `idris2`), then `./dev build`, fixing these exact known sites at their real root causes:

| File & Lines | Axis | Required Fix |
| --- | --- | --- |
| `compiler/checker/src/Libraries/Data/VarSet/Core.idr:23,31` | **W3.3a** | Update `MkVar {varIdx} _` pattern matches to 1-arg `MkVar ix` (`Ix = Int`) if `Core/Covered.idr` is retained (or delete `VarSet/Core.idr` under W3.5 §3.2). |
| `compiler/checker/src/Idris/Snapshot.idr:343-351` | **W3.1a** | Update `reportGoals` from `lookupCtxtExact (Resolved i)` matching `Hole _ WrittenGoal` to `lookupMeta i` matching `isOpenWrittenGoal e` (`metaEntryTypeTerm e`). *(Invariant: `CheckedWorld`/`SlotTable`/`decodeFrozenEntry` only ever touch committed `GlobalDef`s — 0 metas enter snapshots.)* |
| `compiler/checker/src/Idris/Elab/Interface.idr:152` | **W3.3a** | Replace `Local _ _ Z First` / `S` Peano index with `Local _ _ 0` (`Ix = Int`). |
| `compiler/checker/src/Core/Context/Context.idr` | **W3.1a** | Once `Idris/Snapshot.idr` and `Front/Lower.idr` no longer match `Def.{Hole,BySearch,Guess,ImpBind,Delayed}` / `HoleInfo`, delete those retired constructors. |
| `compiler/front/src/Front/Lower.idr:189-215, 407` | **W3.1a** | Delete `isSolution info.holeInfo` `expose` rewrite (`GlobalDef` has no solved holes) and dead `Hole {}` arm. |
| `compiler/front/src/Front/Lower/State.idr:813-868` | **W3.4a/b** | Single 55L chokepoint for all **91** `readTypeBy` / `normaliseHead` calls across `Front/`: force `VGlue` via `whnfView` here (`0` edits needed in the 91 callers). |
| `compiler/front/src/Front/Lower/Case.idr:321-355, 700-727` | **W3.3a/4a** | Drop erased `prf` field on `Case idx prf scTy alts` and force `VGlue` via `whnfView`. |
| `compiler/front/src/Front/Lower/RelParam.idr:168, 814` | **W3.3a/4a** | Replace Peano `Z`/`S` on `Local` index (`L168`) with `ix == 0`/`ix - 1` (`Int`); wrap `NF` head match (`L814`) in `whnfView`. |
| `compiler/front/src/Front/Lower/Env.idr:115-120` | **W3.3a** | Direct `Int` index lookup (`ix == 0` / `ix - 1`) replacing Peano `Z`/`S`. |
| `compiler/front/src/Front/Lower/Tail.idr:426`, `SumType.idr:357`, `Hooks/Util.idr:115` | **W3.3a** | Direct `Int` `Ix` comparison on `Local`. |
| `compiler/front/src/Front/Lower/Call.idr` (`pickCallFc`) & `TTImp/Elab/App.idr` | **Test Bucket 5b** | Fixes `crash-library-at-caller`: in `Main.idr:31` (`printLn (runIdentity (Id 100 `div` Id r))`), outer span is `31:25..31:42` and operator `IVar` span is `31:32..31:37`. `App.idr` synthesizes `{auto conArg : Integral (Identity Int)}` using `31:25` instead of `31:32`, and `pickCallFc st (31:32) (31:25)` picks `31:25` (`TCInline` dict `Ref` FC). Prefer enclosing call's `userLoc` for `TCInline` dictionary args (or unfold `Constraint (Num ty)` in `formedConstructor`). **Zero test weakening.** |
| `compiler/front/src/Front/Lower/SumType.idr:997` | **Test Bucket 6** | Fix `dependent field in constructor Prelude.Basics.(::): a value here has no known runtime type` hit by `tests/traversal-at-a-monoid-indexed-by-a-runtime-value` (`Prelude/Types.idr:701:19`). |
| `tests/packet-boundary/A/src/Sequence.idr:60-64` | **Test Bucket 6** | Fix `MkPacketRep` `toRep`/`fromTo` (`Can't solve constraint between: length ys and n`) after inductive `Extents` restore (drop `(n : Nat)` on `PacketRep` or quantify `{0 k : Nat}` on `toRep`/`fromTo`). |

Also verify the 6 prior `./dev test` buckets all pass in full `./dev test`:
1. **Bucket 1 (34 tests):** `UOp/Emit/LLVM/Constants.idr` (`emitBigIntConst` LLVM 24 GEP `ptrtoint (ptr getelementptr inbounds nuw (i8, ptr @__idris_big.N, i64 1) to i64)` + `RtStrScalarAt`, `RtExit`, `RtBigCmp`, 7 slow big ops). *(Note: also verify `CBig >= 2^62` in both instruction and static-global contexts across `arm64`, `x86_64`, `wasm64`.)*
2. **Bucket 2 (31 tests):** `UOp/Pass/Rewrite/Engine.idr` (Gate 4 `promoteSelfBigLoopST` entry-guarded `0 <= p <= 2^62 - 1` fast `RgnLoop`, `CastNumNarrow` `TInt W64 Unsigned -> CastBitcast`, `fitsI64Bounds` + `topBounds`, `pruneFix`, transitive `rNonBig`).
3. **Bucket 3 (6 tests + `idris2ts{,-browser}`):** `UOp/Arena/Typing.idr` (`checkPrefixes` distinguishing `RustValue RustBuffer` handles from raw slice pairs for `Data.Buffer.*`, `System.File.Buffer.*`, `Concurrent.Shard.send`, `Hash.KT128.Internal.*`).
4. **Bucket 4 (1 test: `builder-across-framed-calls`):** `UOp/Rust.idr` (`MatchCpuProfile` for cross-target `--emit=llvm` `ProfileOnly`; `InstalledRuntime` keeps `MatchExactTarget`).
5. **Bucket 5a (`integer-bits`):** `runtime/rust/numeric/bitwise.rs` (`idris_rt_big_{and,or,xor}_slow`).
6. **Bucket 6 (38 `[UNSUPPORTED]` tests):** `libs/idris-array/` inductive `Extents.{Lin,(:<)}` & `Index.{Lin,(:<)}` + `Layout/Representation.idr:30-33`.

### 2.2 Exact 7/7 W2.5/W2.6 LLVM IR Verification Gates (Check Against Fresh `./dev build`)
1. **Unboxed `Either Error a` across distinct keys:** `0` heap cell, `0` `sret` in emitted LLVM IR; per-slot drop on `Left` only.
2. **`width == 1` unboxed forwarding & `width ≤ 4` / `≤ 32B` inline unions:** pass by value directly in IR.
3. **`0`-tagged `2x` `Nat`/`Integer`:** `(a | b) & 1 == 0`, `@llvm.{sadd,ssub,smul}.with.overflow.i64`, `0` `- 1`/`+ 1`/`| 1` fixups, `#[cold]` `@idris_rt_big_{add,sub,mul}_slow`, heap untag `and i64 ..., -2`.
4. **Gate 4 `SmallNat` register loops (`sumTo (String.length s) 0` and `finLoop : Fin 64 -> Int -> Int`):** OPT LLVM IR loop body contains **`0` `TBig`, `0` `emitOnHeapBig`, `0` `and i64 ..., 1`, `0` `idris_rt_last_cell`, `0` `idris_rt_free_token`, `0` `idris_rt_big_pred_slow`**; slow `TBig` fallback still produces exact result for `>= 2^62`.
5. **Unboxed `UOp.Id`:** compiles to raw `i32` (`Bits32`) with `0` `TBig` / RC checks.
6. **Bitcode-first `R2I\x06` & target-accurate `prim__os`:** direct `@idris_rt_*` calls, `0` hardcoded `"darwin"` literal, `0` `@*prim__*` leftovers.
7. **Zero GMP:** `0` `__gmp`/`gmp` symbols in emitted `.ll`, compiled executables (`llvm-nm`), and all 4 runtime archives (`libidris_rt.a`, `libidris_rt_checked.a`, `idris_rt.thin.o`, `wasm64-unknown-unknown/libidris_rt.a`).

### 2.3 Exact 5-Defect Mutation Proof Anchor Table
Inject each defect sequentially on a clean tree, rebuild only the mutated crate/package into a scratch copy of the hosted compiler, assert the consolidated suite **fails** with the expected diagnostic, unconditionally byte-restore (`0`-byte `git diff` + SHA-256 check), and re-verify `5/5` post-revert PASS:

| # | Defect | Exact File & Lines | Mutation | Fixture | Expected Failure Caught |
| ---: | --- | --- | --- | --- | --- |
| 1 | `wrong-exit-code` | `runtime/rust/end.rs:45` | `exit(code)` → `exit(code ^ 1)` | `tests/exit-with/cases.tsv` | `[FAILED] exit-with` · expected exit 1, got 0 |
| 2 | `wrong-arith-width` | `compiler/uop/emit/UOp/Emit/LLVM/ScalarOps.idr:282-288` | 7-bit mask `& 127` on `lI8` `CastNumNarrow` | `tests/bits8-past-127/cases.tsv` | `[FAILED] bits8-past-127` · stdout mismatch |
| 3 | `missing-drop` | `compiler/uop/emit/UOp/Emit/LLVM/Control.idr:455-460` | `InstDrop _ => bindVal fc uid unitVal` | `tests/list-length/Main.idr` | `[FAILED] list-length` · `cells live at the end:` (`SIGABRT`) |
| 4 | `uniqueness-violation` | `compiler/uop/pipeline/UOp/Pass/Perceus.idr:1410-1422` | `checkUniquenessPromises _ _ _ = Right ()` | `tests/in-place-forwarding-wrapper-shared/Main.idr` | `[FAILED] ...` · refusal emitted unexpected executable prog |
| 5 | `wasm-import-leak` | `compiler/uop/emit/UOp/Emit/Wasm.idr:285-292` | Emit `env.leak` import + call in `@run` | `tests/wasm-library/check.mjs` | `[FAILED] wasm-library/builtin` · `Imports argument must be present` |

### 2.4 Hard Exit Gates for Section 2 (ALL Required)
- [ ] `compiler/checker/idris-llvm-checker.ipkg` and full `./dev build` exit `0`.
- [ ] `./dev uop-check` exits `0` (**0 breaches**, **0 raised ceilings**).
- [ ] `./dev check-archive` exits `0` (all runtimes).
- [ ] `./dev devices` exits `0`.
- [ ] `./dev test` exits `0` (**100% pass**, checked + release runtimes, 0 unexpected failures/unsupported/timeouts, including `runtime-limbs/builtin` exhaustive + expanded `runtime-bigs/builtin`).
- [ ] `./dev wasm-test` exits `0`.
- [ ] `tsc -p packages/idris2ts/tsconfig.json --noEmit` exits `0`.
- [ ] `cargo test --workspace --offline` in `packages/rust2idris` exits `0`.
- [ ] `sh tools/licenses.sh`, `sh tests/licenses/run`, and `BUILD.bazel` audit (0 stale/missing paths) ALL exit `0`.
- [ ] **7/7 W2.5/W2.6 LLVM IR Receipts** (Section 2.2) PASS.
- [ ] **5-Defect Mutation Proof** (Section 2.3) PASS (`5/5` caught, `0`-byte `git diff` revert, `5/5` post-revert PASS).
- [ ] **`./dev self` Byte-Identity & Speedup Receipt:** Uncontended `./dev self` exits `0` with recorded SHA-256 proving **`stage 2 == stage 3` exact byte identity** across: (a) `<run>/stage2/idris-llvm` vs `stage3/idris-llvm`, (b) `stage2/idris-llvm.uirm` vs `stage3/idris-llvm.uirm`, (c) `stage2/idris-llvm.idris-build` vs `stage3/idris-llvm.idris-build`, (d) all 15 installed packages in `stage2/prefix` vs `stage3/prefix`, and (e) Stage 3 compiling & running a fresh standalone client (`rc=0`, verified stdout). Speedup **≥ 2.0×** vs Wave 1 baseline with `0` unchanged-body `Inline` `linkProgram` re-scans.
- [ ] **Real 64-Bit Linux Strict-Host Receipt:** On a supported 64-bit Linux host with `sysctl vm.overcommit_memory = 2` (restored via `trap`), active `ulimit -v`, and cgroup `64 MiB`, all strict-host & Unix exit-table cases (`0`, `n`, `1`, `111` OOM, `126`, `SIGABRT`) pass with **0 failed / 0 skipped / 0 unsupported**, plus `tests/runtime-limbs/exhaustive.rs` + 3/3 mutants pass on Linux `aarch64` AND `x86_64` (`-C target-feature=+bmi2,+adx` and baseline).
- [ ] Committed & pushed to `origin/main` (`HEAD == origin/main`).

---

## 3. WAVE 3 — Benchmarks, 59-Verdict Hostile Soundness & Complete `≤ 40,000 LOC` Checker Shrink

### 3.1 Kovács `bench/elaborator/` Baseline vs Targets (All 4 Must Exit `0`)
Wave 2 pre-transplant baseline (measured against `build/hosted/run.ubpvGbop`, 60s timeout):

| Benchmark | Stock Idris 2 Ref | Wave 2 Baseline | Wave 3 Hard Gate | Root Cause Fixed by Merged W3.2a |
| --- | ---: | ---: | ---: | --- |
| `bench/elaborator/stlc.idr` | `1.18s` | `1.704s` (`rc=3`) | **≤ 0.15s** | `Core/LinearCheck.idr:460-478` `elimSpine` lacked `NApp _ (NMeta {}) _` arm when called eagerly inside `admitAndCommit`. |
| `bench/elaborator/stlc5k.idr` | `43.70s` | `38.595s` (`rc=3`) | **≤ 1.50s** | Same premature rejection + quadratic meta/frontier/quote cost. |
| `bench/elaborator/stlc10k.idr` | `129.64s` | `>60.0s` TIMEOUT | **≤ 3.50s** | Same + `inScope`/lambda/bindIfUnsolved/checkRestApp fixes (W3.4c). |
| `bench/elaborator/stlc_lessimpl10k.idr` | `52.03s` | `48.550s` (`rc=3`) | **≤ 2.50s** | Same. |
| **Asymptotic Scaling Law** | — | — | **`t(10k) / t(5k) ≤ 2.4`** | Proves near-linear scaling (no hidden quadratic blowup). |

### 3.2 Hostile Soundness 59-Verdict Suite (`tests/checker-w3-*`)
Pre-W3 baseline matched `48/59` exact (`56/59` polarity). Close all 11 items without weakening any refusal:
1. **Fix `#13 qtt-0-auto-search-erased-ok` fixture syntax typo:** `{0 auto w : Witness}` → valid Idris 2 `{auto 0 w : Witness}`.
2. **Verify `#12 qtt-0-leak-via-auto-search` is REFUSED (`rc=3`):** Wave 2 `AutoSearch` falsely accepted solving runtime `{auto w : Witness}` with erased `(0 w : Witness)`. Closed by `AutoSearch.localCandidates` multiplicity check + W3.2a `admitAndCommit` (`fastCheckQTT`).
3. **Verify `#7 qtt-1-consistent-case-ok` is ACCEPTED (`rc=0`):** `False => S (consume tok)` inside `case id b`.
4. **Align 8 negative diagnostic substrings** (`#3`, `#15`, `#16`, `#20`, `#27`, `#33`, `occurs-escape-refused`, `elab-op-refused`) — all 8 already refuse `rc=3`, differing only in error text (`renameNF` `StrongCycle` emits `CyclicMeta` directly for `#15`/`#16`/`#20`/`occurs-escape-refused`).
5. Run a **5-mutant soundness check** confirming weakened QTT / occurs-check / auto-search / coverage checks fail the suite.

### 3.3 W3.5 Structural Shrink Roadmap (`compiler/checker/**/*.idr` incl. `known/`: `56,829L → ≤ 39,180L`)
*(Honest whole-glob budget — zero comment/blank-line gaming; `Core/ParallelCheck.idr` already relocated to `tools/idris/` as `0L` repo net.)*

| ID | Subsystem | Cut Mechanism | Target Net Δ (`LOC / SLOC`) |
| --- | --- | --- | ---: |
| **S2** | `Idris/REPL/{Opts,Common}.idr` & `ROpts` | Delete both files (`-2f, -143L`); move `VerbosityLvl` to `Session`, `(currentElabSource, naturalSource)` to `Defs`, `emitWarning*`/`iputStrLn` to `Idris/Error.idr`, `resetContext` to `Idris/ProcessIdr.idr`; strip `139` dead `import Idris.REPL.*` + `{auto o : Ref ROpts REPLOpts}` lines across 30 checker files + `Front/Main.idr:33,90,121-126,184` + `UOp/Schedule/Contraction.idr:25,715`. | **−230 / −192** (`checker`) |
| **S3** | `Core/TT/*` + `Env` + `Scoped` | Unindexed `RawTerm` + `Ix = Int` retires `IsVar`, `Thin`, `Weaken`, `SubstEnv`, `CompatibleVars`, `Scoped.idr`, `Subst.idr`, `Term/Subst.idr`, merges `Binder.idr`. | **−1,372 / −1,062** |
| **S4** | `Core/Unify*` + `Context*` + `Meta/*` | Complete `MetaStore` + `UndoTrail` + `FrontierGraph` + fused `rename` cleanup (deleting dead `Covered`/`cover`/`shrinkType`/`closed`/`PatternVars`/`abstractLocals` + `Def.{Hole,BySearch,Guess,ImpBind,Delayed}`). | **−1,364 / −1,084** |
| **S5** | `Core/Normalise/*` + `Value` + `NbE` | Merge `Evaluation.idr` into `Value.idr`, streamline `Run.idr` (`943→560L`). | **−1,014 / −833** |
| **S6** | `Stored` + `TTC` + `Binary/*` + `*/TTC.idr` | Unindexed `RawTerm` kills 478L `Root`/`Rest`/`inScope` proof tower in `Stored.idr` (`788→290L`); `putSum`/`getSum`/product combinators in `Core/Binary.idr` shrink `Core/TTC.idr` (`1,320→690L`) & `TTImp/TTC.idr` (`411→195L`); merge `Libraries/Utils/Binary.idr`, `Core/Binary/{Checked,Tables}.idr`, `Idris/Syntax/TTC.idr` (`-4f`). | **−2,073 / −1,700** |
| **S7** | `Case/*` + `Coverage` + `AutoSearch` + `LinearCheck` | Retire dead `RunTime` phase in `CaseBuilder.idr` (`1,601→960L`, since `Front/Lower/Case.idr` lowers `PMDef` directly); merge `Case/Util.idr` into `Coverage.idr` (`771→540L`); unindex `AutoSearch`/`LinearCheck`. | **−1,237 / −950** |
| **S8** | `TTImp/**` (`36f → 20f`) | Bundle `ElabCtx` + `ElabRefs` (`−540L` sig tax); merge 16 0-external-caller satellites (`Elab/{As,Hole,Dot,Quote,Rewrite,RunElab,Lazy,Local,Binders,Utils}`, `Process{Transform,Params,Builtin,FnOpt}`, `ProcessDecls/Totality`, `BindImplicits` — keeping `%macro`, `%transform`, and `%runElab` refusal 100%); deduplicate `Process{Data,Record,Def}`. | **−3,654 / −2,873** |
| **S9** | `Idris/**` (`16f → 10f`) | Merge `Desugar/Mutual`, `Syntax/{Builtin,Pragmas}`, `Package/Types`, `CommandLine`, `Pretty`+`Resugar`; deduplicate `Desugar`, `Error`, `Package`+`SetOptions`, `Elab/{Interface,Implementation}`. | **−2,198 / −1,811** |
| **S10** | `Parser/*` + `Idris/Parser/*` (`14f → 10f`) | Table-driven token/keyword dispatch in `Parser/Lex.idr` (`992→690L`) + `Reserved.idr` (`667→380L` via S12 `knowngen`); merge `Parser/{Warning,Support/Escaping}`, `Lexer/{Property,Tables}`, `Idris/Parser.idr`. | **−1,607 / −1,415** |
| **S11** | `Libraries/*` + `Termination/*` + `Algebra/*` | **Preserve all 10 externally-imported `Libraries.*` modules** (`ANameMap`, `IntMap`, `List.SizeOf`, `NameMap`, `NatSet`, `SnocList.SizeOf`, `SparseMatrix`, `StringMap`, `VarSet`, `WithDefault`) plus `Levenshtein`, `Prettyprinter`, `Bounded`, `Utils.String`. Delete 5 W3.3a-obsoleted modules (`List.Thin`, `List.LengthMatch`, `List01.Quantifiers`, `VarSet.Core`, `IMaybe`); merge 7 single-caller satellites (`Utils.Binary`, `UnionFind`, `Shunting`, `List.Finite`, `List01`, `List.Extra`, `UserNameMap`) and `Algebra/*`/`Termination/References`. | **−1,237 / −950** |
| **S12** | `known/*` + `Core/Name/*` + `Core/*` misc | Move `ConInfo` (10L) into `Core/TT.idr` & delete `Core/CompileExpr.idr` (`25L`); replace `Core/Options/Log.idr` (`70L`) with 6L `validLogLevel`; prune 0-caller `Core/Directory.idr` (`localSourceCandidates`, `extraSearchDirectories`, `listOfExtensionsStr`, `collectLocalSources`, `−85L`); merge `Primitives/{Host,Names}`; **`knowngen` single `Vector 230 (String, IdentClass)` table** replaces duplicate 234-line `knownText`/`knownClass` functions (`Core/Name/Known.idr` `1,080→510L`, `−570L`; `Generate.idr` `−95L`; `Reflect.idr` `435→307L`). | **−973 / −860** |

### Hard Exit Gates for Section 3 (ALL Required)
- [ ] All 4 `bench/elaborator/` benchmarks exit `0` within limits (`stlc ≤ 0.15s`, `stlc5k ≤ 1.50s`, `stlc10k ≤ 3.50s`, `stlc_lessimpl10k ≤ 2.50s`, `t(10k)/t(5k) ≤ 2.4`).
- [ ] `tests/checker-w3-*` **59/59** exact match + 5-mutant soundness check catching regressions.
- [ ] Stage 2 typecheck of `idris-llvm-checker` **≥ 3.0× faster** than Wave 2 baseline with strictly lower peak physical memory footprint.
- [ ] `compiler/checker/**/*.idr` **≤ 40,000 LOC** (both LOC and SLOC); `compiler/**/*.idr` **≤ 105,000 LOC**.
- [ ] `./dev self` (`stage 2 == stage 3`), `./dev build`, `./dev uop-check`, `./dev check-archive`, `./dev devices`, `./dev test`, `./dev wasm-test`, `sh tools/licenses.sh` ALL exit `0`.
- [ ] Committed & pushed to `origin/main` (`HEAD == origin/main`).

---

## 4. WAVE 4 — Hotz 10-411 / `tinygrad` + Resident `gpucc` + All-In Bazel & BLAKE3 Unification

### Exact Cutovers
- **W4.1 — Single Canonical Flat SoA `UOp` IR:** Delete `UOp.Typed` duplicate AST and all per-pass proof-wrapper towers that echo runtime checks (strict Brooks's Limit). Unify on ONE flat dense SoA `UOp` arena (`opTag`, `tyCode`, `phase`, `vmin`/`vmax`, `src`, `imm64`, `rgnId`, `fnId`) with ONE fast admission verifier and ONE incremental body verifier. Retire **all** remaining `Either String` / `Maybe String` in `compiler/uop/` and `compiler/front/`. Retain load-bearing proofs (wire completeness, Perceus/reuse/frame credit arithmetic, TensorCore fragment bijections, producer-to-emitter authorization, rewrite soundness incl. eager faults).
- **W4.2 — Unified `PatternMatcher` + `GraphRewrite` + `Symbolic` Engine (10-411 W1–W5):** Finish collapsing any remaining imperative simplification/folding/transition/DCE/array-fuse walkers into ONE hash-consed declarative `PatternMatcher` + bottom-up `graphRewrite` + `vmin`/`vmax` divmod symbolic algebra preserving eager fault semantics.
- **W4.3 — Full 10-411 W6–W12 ML Stack Inside `UOp`:** Add the 6 movement ops (`Reshape`, `Expand`, `Permute`, `Pad`, `Shrink`, `Flip`) + `rangeify` (`RANGE`, `BUFFERIZE`, `AFTER`) keeping closed opcode cap `≤ 45`. Hard-delete `UOp.Schedule.Search` (1,144L hardcoded contraction reverse-engineer) and manual `im2col`/`gemm` stitching in `libs/idris-ml-metal/ML/UNet/Metal.idr`. Replace `UOp/Schedule/*` + `GpuCommon` + `Metal/*` + `PTX/*` with explicit `AxisType` transforms (`Global`, `Local`, `Warp`, `Upcast`, `Unroll`, `GroupReduce`, `Wmma`) + bounded BEAM autotuning + ~300L linearizer + thin verified Metal & PTX renderers (**≤ 4,500L** combined with device stack). Add `UOp.Gradient` (≤ 400L) reverse-mode autodiff over `UOp` DAGs.
- **W4.4 — Resident Zero-Copy `gpucc` Middle-End + Physical CUDA/PTX Runner:** Hard-delete the 3-process `.bin`/`job.tsv`/`[receipt]` disk round-trip in `UOp.Emit.GpuBatch` and `Array.Device`. Bind the native SoA `UOp` arena zero-copy (`MTLBuffer` `storageModeShared` / pinned CUDA memory) and run 4 data-parallel passes in VRAM across all ~76k self-compile functions: (1) parallel arena verifier, (2) fixpoint pure rewriter + O(log d) pointer-jumping copy-prop + prefix-scan stream-compaction DCE, (3) parallel call-graph BFS & inline cost matrix, (4) parallel bitvector liveness/borrow/Perceus dataflow. Add physical CUDA/PTX driver runner (~250L in `packages/device-hosts/`).
- **W4.5 — All-In Bazel + BLAKE3 Single-Graph Unification:**
  1. **Single canonical build graph:** Today the repo maintains **three** duplicate dependency graphs (`*.ipkg`, `BUILD.bazel` / `bazel/idris.bzl`, and `tools/idris/{Packages,SelfPlan}.idr`). Make `BUILD.bazel` the **sole** repo build graph. Delete all internal `*.ipkg` files, compiler-side `Idris.Package.*` planner/installer code, and duplicate `tools/idris/{Packages,SelfPlan}.idr` graphs. Auto-generate per-module Bazel targets via `idris-llvm --emit-bazel` (zero manual per-file boilerplate). Synthesize a throwaway `.ipkg` inside `bazel-bin` **only** in `bazel/idris.bzl` for the legacy Stage 0 stock-`idris2` seed. Preserve standalone zero-config `idris-llvm Main.idr -o main` for end users (external `.ipkg` conversion stays outside compiler core if ever needed).
  2. **Three-tier Bazel early-cutoff compilation:**
     - `idris_check` (per-module): emits canonical **`.tti`** (public signatures + `public export` defs only, stripped of comments, spans, and `private`/`export` bodies) + `.ttc` body. Downstream modules depend on `.tti`, not `.ttc` — editing comments or `private`/`export` bodies hits **100% Bazel early cutoff** (zero downstream re-typechecks). *(Dependent-type honest tradeoff: `public export` bodies reduce in downstream types, so they belong in `.tti` and legitimately cascade.)*
     - `idris_lower` / `idris_emit` (per-CGU): emits ThinLTO `.bc` keyed by BLAKE3-stable symbol/CGU IDs (replacing sequential `f0..fN` numbering so unrelated additions don't renumber and bust every downstream LLVM cache entry).
     - `idris_link`: links cached `.bc` + `idris_rt.thin.o` + `libidris_rt.a` via ThinLTO + `lld`.
  3. **Replace `Hash.KT128` (K12) with BLAKE3 end-to-end:** Replace K12 in `libs/idris-hash` with **BLAKE3** (`1 KiB` chunks, 7-round `u32` ARX, native `derive_key` + XOF — faster than K12's `8 KiB`-leaf Keccak sponge on 64 B–8 KiB compiler inputs and simpler on Wasm/NEON/AVX2). Pair with Bazel's built-in `--digest_function=blake3` (do **not** fork Bazel's wire protocol!). Use BLAKE3 across `.tti` interface digests, `Core.Identity.ttcVersion`, `.ttc`/`.uirm` receipts, and stable symbol/CGU IDs `blake3(module, qualName, specKey)`.

### Hard Exit Gates for Section 4 (ALL Required)
- [ ] **50% Compiler LOC Victory Gate:** `compiler/**/*.idr` **≤ 85,000 LOC** (≥ 50.3% reduction vs `c9d35811`, verified in both LOC and SLOC); `compiler/uop/**/*.idr` **≤ 28,000 LOC**; `UOp/Schedule/*` + `compiler/uop/device/*` **≤ 4,500 LOC**; closed `Op` count **≤ 45**; `UOp.BoundsCheck` 0 breaches, 0 raised ceilings, **0** `Either String` / `Maybe String` in `compiler/uop/` and `compiler/front/`.
- [ ] **10-411 W1–W12 Physical-Hardware ML Gates:**
  - Auto-fused `ML.UNet` forward + backward on physical Metal (`atol=1e-4, rtol=1e-3` vs CPU f32, no manual `im2col`/`gemm` stitching, matches/beats prior latency).
  - 4096³ GEMM (Metal & PTX) via general `rangeify` + `AxisType`/`Wmma`, **≥ 75% hardware peak**.
  - FlashAttention (`N = 4096`, fwd + bwd) via `rangeify` + online tiled reduction, **proven O(N) HBM scaling**.
  - Multi-layer Transformer / Mini-Qwen training (`≥ 20` steps on physical GPU, finite-diff grad check `< 1e-3`, monotonically decreasing loss, verified real GPU timestamps `gpu_end_s > gpu_start_s > 0`).
- [ ] **Resident `gpucc` Wall-Clock Victory Gate:** In-process zero-copy (0 `.bin` files, 0 subprocesses), **100% bit-for-bit SHA-256 parity** with CPU reference (incl. error-injection fuzz corpus), **≥ 3.0× faster** wall-clock than optimized CPU reference on the full ~76k-function self-compile module.
- [ ] **W4.5 All-In Bazel + BLAKE3 Gate:**
  - `0` internal `*.ipkg` files committed under `compiler/` or `libs/`; `0` `Idris.Package.*` in compiler core; standalone `idris-llvm Main.idr -o main` verified working.
  - Private/abstract body edit in a mid-graph module triggers **0 downstream `idris_check` reruns** under Bazel (verified via `--explain` / execution log) and hits cached `.bc` for unchanged CGUs via BLAKE3-stable symbol IDs.
  - `Hash.BLAKE3` replaces `Hash.KT128` (`0` leftover `KT128` refs), matching Bazel `--digest_function=blake3` with official test vectors + Wasm64 + NEON/scalar parity.
- [ ] **Full Self-Host, Strict-Host & Cross-Platform Gate:** `./dev self` (or Bazel `self_host_parity_gate`) `stage 2 == stage 3` SHA-256 **≥ 4.0× faster** than Wave 1 baseline; all local gates + Linux strict-host + physical CUDA/PTX runner pass with **0 skips**; accurate SPDX/NOTICE/`THIRD-PARTY.md` for any `tinygrad`/`gpucc` (`MIT`) derived code; committed & pushed (`HEAD == origin/main`).

---

## 5. Wave Receipt Ledger

| Wave | Commit SHA | `compiler/**/*.idr` LOC (SLOC) | Delta vs `c9d35811` | Delta vs `b5e1aed4` | `runtime/rust/**/*.rs` | `tests/` Files | `stlc10k` | `./dev self` & `s2==s3` | Gates Verified |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Baseline | `c9d35811` | 170,959 (141,209S, 402f) | `0` | `+8,490L` | 13,795L (59f, +GMP) | 5,030 | — | Unbuilt | None |
| Wave 1 | *git log* | 140,000 (114,760S, 336f) | −30,959L (−26,449S, −66f) | −22,469L (−18,746S, −37f) | 9,991L | 5,017 | — | — | `compiler`, `build`, `uop-check (31/31)`, `check-archive (24)`, `devices`, `test (1,820/0 fail)`, `wasm-test`, `idris2ts`, `rust2idris`, `BUILD.bazel` |
| W2 Ckpt #1 | `ee9a1379` | 135,002 (110,796S, 329f) | −35,957L (−30,413S, −73f) | −27,467L (−22,710S, −44f) | 9,173L (7,801 core + 1,372 `limbs.rs`, **0 GMP**) | 1,637 (−3,393f) | `>60s` timeout (baseline) | Pre-self | `build (489s)`, `uop-check (37/37)`, `check-archive (28)`, `devices`, `runtime-limbs` (arm64 Darwin + aarch64 Linux + 3/3 mutants), `runtime-bigs` |
| W2+W3 Merge | `0311c67a` | 135,676 (112,872S, 332f) | −35,283L (−28,337S, −70f) | −26,793L (−20,634S, −41f) | 9,194L (**0 GMP**) | incl. `checker-w3-*` | pending | pending | Unbuilt merged checkpoint; `licenses.sh` `rc=0`, `ipkg` `162/162` |
| README | `74cd03a5` | unchanged | unchanged | unchanged | unchanged | unchanged | pending | pending | Evergreen `README.md` |
| Wave 3 Final | *pending* | *target ≤ 105,000* (checker ≤ 40k) | *target ≤ −66k* | *pending* | — | — | *≤ 3.5s* | *checker ≥ 3× + s2==s3* | + 4 `stlc*` (`t10k/t5k ≤ 2.4`), 59/59 hostile soundness + 5 mutants |
| Wave 4 Final | *pending* | *target ≤ 85,000* (`uop` ≤ 28k) | **≥ −50.3%** | *pending* | — | — | *≤ 3.5s* | *≥ 4× + s2==s3* | + U-Net, 4096³ GEMM ≥75%, FlashAttn O(N), LLM train, `gpucc` ≥3×, PTX runner, **W4.5 Bazel+BLAKE3** |
