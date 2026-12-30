<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

**Dependent types and linear ownership, compiled like a systems language — with a closed 38-op IR, no GC, no MLIR, and no runtime proofs.**

Write invariants in Idris 2 types, prove them once at compile time, erase every proof to zero bytes, and emit native LLVM 24 binaries, freestanding zero-import Wasm64 libraries, Apple Metal kernels, or NVIDIA Blackwell PTX — all from a `%default total` compiler written in Idris 2 itself.

No tracing garbage collector. No Chez Scheme at runtime. No MLIR C++ tree, no TableGen, no ODS.

> **Status:** `main` is under active architectural cutover (see [Roadmap](#roadmap) and [TODO.md](TODO.md)). A checkout can fail to build mid-cutover. Check the [Verification](#check-a-change) commands and [What Is Proved vs. Assumed](ARCHITECTURE.md) for exactly what is proven today.

---

## Why should anyone care?

Systems and ML compilers usually force a three-way trade-off:

- **C, Rust, and Zig** give you flat memory, predictable stacks, and real hardware control — but push length proofs, index bounds, state-machine protocols, and kernel legality onto runtime checks or human discipline.
- **Idris, Lean, and Haskell** let you express those invariants in the type system — but historically ship behind a tracing GC, Scheme/C runtime, boxed polymorphism, or unpredictable allocation.
- **MLIR, TVM, and XLA** target CPUs and GPUs — at the cost of hundreds of thousands of lines of C++, sprawling dialects, TableGen/ODS machinery, and brittle pass contracts.

`idris-llvm` bets that all three problems have the same root cause: **losing facts too early and duplicating representations across passes**.

If the compiler keeps the facts established by Quantitative Type Theory (QTT), lowers directly into one tiny closed **38-op Scoped-Region UOp IR** (hard cap ≤ 45), and runs total Idris 2 passes over it, then:

| Property | How `idris-llvm` does it |
| --- | --- |
| **Proofs cost zero bytes** | Quantity-`0` arguments vanish before codegen. Erased premises (`LT`, `LTE`, `Fin`, `Equal`, `Void`) are trusted **only** when their transitive `refersTo` closure is total, covering, strictly positive, and escape-hatch-free. |
| **Zero-GC counted memory** | [Borrow inference](compiler/uop/pipeline/UOp/Pass/Borrow.idr) + [Perceus](compiler/uop/pipeline/UOp/Pass/Perceus.idr) + [FBIP reuse](compiler/uop/pipeline/UOp/Pass/ExpandReuse.idr) + [destination-passing TRMC](compiler/uop/pipeline/UOp/Pass/Destination.idr). Raw, untagged heap pointers (Apple Silicon DMP friendly). Reference cycles (`knots`) and unproven `in_place` claims on quantity-`1` parameters (`uniqueness`) are refused at compile time. |
| **Statically bounded stacks** | Tail calls (`tailcc`/`musttail`) never grow the stack. Eligible recursion stays on the native stack within a verified 192-frame budget before spilling to headerless, linkless contiguous LIFO frame stacks ([`runtime/rust/frames.rs`](runtime/rust/frames.rs)). Acyclic native stack depth is computed from LLVM `.stack_sizes` and frame-size reports. |
| **One tiny IR, no MLIR** | 38 instruction families in [UOp.Op](compiler/uop/kernel/UOp/Op.idr) — pure values kept strictly separate from ordered statements. No MLIR C++, no TableGen, no ODS, no `specgen`. Mechanical token and error-typing ceilings enforced by [UOp.BoundsCheck](compiler/uop/checks/UOp/BoundsCheck.idr). |
| **No cheating by optimization** | Evaluation is **eager**. Unused computations that can divide by zero or crash still run in order. Passes return incremental [DeltaRow edit evidence](compiler/uop/kernel/UOp/Arena.idr); emission requires an admitted graph and matching transformation evidence. |
| **Monomorphic by construction** | Bounded polymorphism compiles via specialization, closed sums, and defunctionalization. Megamorphic constructs fail with a structured 4-field `unsupported` error (`what`, `where`, `why`, `guidance`) — never silently boxed. |
| **Strict-host discipline** | Tiny static Rust runtime (`snmalloc`, `simdutf`, `simdjson`, GMP) commits nothing before use and starts under `vm.overcommit_memory=2` and tight `ulimit -v`, with explicit Unix exit codes (`0`, `n`, `1` crash, `111` OOM, `126` unsupported CPU/page, `SIGABRT` internal error). |

---

## Show, don't tell

### 1. One length, two vectors — zero length checks at runtime

Save this as `Main.idr` in the checkout root:

```idris
module Main

import Data.Vect

%default total

dot : Vect n Int -> Vect n Int -> Int
dot [] [] = 0
dot (x :: xs) (y :: ys) = x * y + dot xs ys

main : IO ()
main = printLn (dot [2, 3] [6, 10])
```

It prints `42`. Both vectors share the same length `n`, so the two clauses are exhaustive. Change `[6, 10]` to `[6]` and it fails during type checking. `n` is erased before codegen — there is no length field to store, no comparison to branch on, and no mismatched-length arm to write.

### 2. Eager faults stay honest through the optimizer

Suppose a caller constructs a discount closure using `900 div capacity` and hands it to a subtotal function that only calls the discount on large orders. At `capacity = 0`, even the smallest order must fail *when constructing the closure*. The optimizer may drop the unused discount, but it **must** keep the division check in order.

`UOp` separates pure instructions (constants, arithmetic, casts, selections) from ordered statements (including field, tag, and array reads that require a live owner), so an unused crash can never be silently erased or hoisted past an observable effect. See the full [UOp execution contract](ARCHITECTURE.md).

### 3. Import `.idr` directly from TypeScript 7.1 over zero-import Wasm64

[`@idris-llvm/idris2ts`](packages/idris2ts/README.md) compiles Idris 2 libraries to freestanding `wasm64-unknown-unknown` (`+simd128`, `+bulk-memory`, `+tail-call`, **zero imports**) and maps them straight into TypeScript 7.1 + Effect 4:

```json
{
  "contentMappers": [
    {
      "package": "@idris-llvm/idris2ts",
      "extensions": [".idr"],
      "options": { "sourceDir": "src" }
    }
  ]
}
```

Each imported `.idr` module exports `{ open: Effect.Effect<Service, ModuleLoadError, Scope.Scope> }` with `Either e a` mapped to `Effect.Effect<a, e, never>`, SHA-256 verification of both the Wasm image and `idris2ts` section, IDRC v1 contract checks, and zero Node imports in browser bundles.

---

## How a program compiles

1. **Check** ([`compiler/checker/src/Core/`](compiler/checker/src/Core/)) — elaborates source, enforces QTT usage counts (`0`/`1`/`ω`), positivity, coverage, and totality.
2. **Lower & erase** ([`compiler/front/src/Front/Lower/`](compiler/front/src/Front/Lower/)) — erases irrelevant arguments, specializes calls, and emits closed-sum **UOp** graphs of typed regions, ordered statements, and explicit exits.
3. **Admit & optimize** ([`compiler/uop/kernel/UOp/Arena.idr`](compiler/uop/kernel/UOp/Arena.idr), [`compiler/uop/pipeline/UOp/Pass/Pipeline.idr`](compiler/uop/pipeline/UOp/Pass/Pipeline.idr)) — verifies types, scope, phase, dominance, and linkage; plans borrows, Perceus retains/releases, FBIP reuse, destination loops, and bounded native + LIFO spill frames. Unchanged bodies retain their verified evidence across edits.
4. **Emit & link** ([`compiler/uop/emit/UOp/Emit/`](compiler/uop/emit/UOp/Emit/), [`compiler/uop/device/`](compiler/uop/device/)) — emits LLVM 24 IR (with ThinLTO + `lld`), freestanding Wasm64, Apple Metal, or NVIDIA PTX, linking statically against everything except the OS C library (`libSystem` / `glibc`).

An arbitrary unverified graph carries no permission to emit: emission requires the admitted source and its matching transformation evidence.

---

## Targets and real workloads

| Target | What ships today |
| --- | --- |
| **Native CPU (LLVM 24)** | ARM64 macOS (16 KiB pages), ARM64 Linux (4 KiB / 16 KiB pages), and x86-64 Linux (4 KiB pages, AVX2/FMA/BMI2 `zen3`/`zen4`/`zen5`). Static linking + ThinLTO + `lld`. |
| **Wasm64 library** | Freestanding Memory64 (`+simd128,+bulk-memory,+tail-call`, zero imports) with [TypeScript 7.1 + Effect 4 host](packages/idris2ts/README.md). |
| **Apple Metal** | Distinct `MetalM2`, `MetalFamily Apple10`, and `MetalFamily Apple11` profiles (`simdgroup_matrix` + Metal 4.0 cooperative tensors). See [device library](libs/idris-array-device/), [U-Net Metal](libs/idris-ml-metal/), [Metal host](packages/device-hosts/Ml/), and [resident projection](workloads/resident_projection/). |
| **NVIDIA PTX** | Ampere `sm_86` and Blackwell `sm_100a` / `sm_103a` with strict `FpContract` tracking. |
| **Sealed Rust FFI & async I/O** | [`rust2idris`](packages/rust2idris/README.md) derives typed Idris 2 bindings, lifetimes, and ABI checks directly from a locked Cargo crate (pinned `rustc`). See the [async PostgreSQL portal workload](workloads/async-postgres/) using the [explicit reactor](runtime/rust/reactor/). |

Device work is explicit: kernel generation, assembly, and execution on a physical device are separate verification steps.

---

## What is proved vs. assumed

A compiler that bootstraps itself only proves it reproduces itself — not that every accepted program is right. [ARCHITECTURE.md](ARCHITECTURE.md) publishes the exact boundary between what is **proved in Idris 2**, **checked per program**, and **assumed from LLVM/OS/hardware**:

- **Proved:** opcode completeness & distinctness, wire encode/decode round-trip (modulo primitive codec laws), switch arrival grouping, Perceus path separation / projection grants / reuse credit arithmetic, concurrency interval coverage & ticket retirement, and LLVM exit transfer decisions.
- **Checked per program:** operand types, scope, phase, dominance, linkage, uniqueness, cycle freedom, totality/erased-premise closures, and acyclic native stack depth from LLVM `.stack_sizes`.
- **Assumed:** primitive wire codec laws, LLVM calling conventions and frame measurements, linker behavior, Rust handoff memory ordering, and physical hardware semantics.

---

## Roadmap

The full four-wave architectural cutover contract lives in [TODO.md](TODO.md):

1. **Wave 1 — Hard Cull & Green Baseline *(done)*:** Hard-deleted `CheckedRewrite`, the `Idris.Resident` daemon, and accumulated cutover bloat (**−59,385 net LOC** across the repo vs. `c9d35811`, **−47,919 net LOC** vs. `b5e1aed4`). All hosted build, `uop-check`, archive, device, contract (`1,820/1,820` executed), Wasm64, `idris2ts`, and `rust2idris` gates green.
2. **Wave 2 — Native Self-Hosting, Perf & Consolidation *(active)*:** Stage 1 (Chez) → Stage 2 (native) byte-identical compiler fixed point already demonstrated across the binary, `.uirm`, build tree, and all 16 packages at **~3.2× lower peak RAM than Chez**; full Stage 2 == Stage 3 qualification, profile-driven self-compile acceleration, Linux strict-host (`overcommit_memory=2`, `ulimit -v`) qualification, package reunification, test-tree compression with mutation proof, and `runtime/rust` shrink are in flight.
3. **Wave 3 — `elaboration-zoo` / `smalltt` Checker Transplant:** Replace stock Idris 2's `GlobalDef` metas and multi-pass unification with a flat `MetaEntry` array, unboxed `Int` de Bruijn levels, fused 1-pass `rename` with full pruning, recursive memoized `VGlue`, and boundary QTT admission (targeting `stlc10k` ≤ 3.5s vs. 129.6s stock).
4. **Wave 4 — Single-UOp ML Compiler & Resident `gpucc` Middle-End:** Unify around one flat SoA `UOp` IR, add the 6 movement ops + `rangeify` + automatic fusion + reverse-mode autodiff (`UOp.Gradient`), target 4096³ GEMM / O(N)-HBM FlashAttention / end-to-end transformer training on Metal & PTX, and run data-parallel compiler passes in resident VRAM.

---

## Build and run

Start from the repository root on ARM64 macOS or a supported 64-bit Linux host. Initialize the pinned sources and inspect the host first.

```sh
git submodule update --init
./dev doctor
```

Read the report even if the command exits successfully. For bootstrap, install Git, Make, a C/C++ toolchain, Python 3, `m4`, `curl`, `tar`, `unzip`, `ccache`, and `rustup`. macOS needs Xcode Command Line Tools and GNU coreutils. Linux needs glibc development files, kernel headers, `flock`, and GNU `time`. The Wasm64 tests also need Node.js with Memory64 support.

```sh
./dev bootstrap
./dev build
```

[Bootstrap](tools/bootstrap.sh) builds the [pinned toolchain](toolchain.lock.json) under `.toolchain/` (LLVM 24 with `clang;lld` only, Chez Scheme, stock Idris 2, GMP, `snmalloc`, `simdutf`, `simdjson`, and pinned nightly Rust) without touching global compilers or shell configs. The second command builds the Chez-hosted compiler, runtime, and packages.

To run the `dot` example above immediately using the same hosted build:

```sh
root=$(pwd -P)
host="$root/build/hosted/$(cat "$root/build/hosted/current.run")"
PATH="$root/.toolchain/chez/bin:$PATH" \
  IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_RUNTIME_DIR="$host/runtime" \
  "$host/exec/idris-llvm" --prefix "$host/prefix" --tool-processes=1 Main.idr -o dot
./dot
```

### Self-host the compiler

```sh
./dev self
tools/compile.sh --tool-processes=1 Main.idr dot
./build/exec/dot
```

The [self-host driver](tools/self.sh) starts from the hosted compiler. Each stage rebuilds all packages in a fresh prefix and compiles the next executable. Stages 2 and 3 must agree byte for byte on the native executable, serialized `.uirm` request, compiler build tree, and installed packages, and Stage 3 must compile and run a fresh client before anything is published.

[The compile wrapper](tools/compile.sh) invokes that published native compiler. Pass `--tool-processes=N` to set the external tool budget, `-p PACKAGE` for an installed package, or `--checked` for runtime memory and ownership checks.

## Check a change

| Command | What it exercises |
| --- | --- |
| `./dev --help` | Commands accepted by the [development driver](tools/idris/Main.idr) |
| `./dev uop-check` | UOp contracts, proofs, and [BoundsCheck](compiler/uop/checks/UOp/BoundsCheck.idr) ceilings |
| `./dev test --filter hello` | One [small program](tests/hello/) with the checked runtime |
| `./dev test` | Full contract suite with checked and release runtimes |
| `./dev wasm-test` | Freestanding Wasm64 library contracts in Node.js |
| `./dev devices` | Device packages and their dependencies |
| `./dev self` | Native bootstrap, stage parity, and client checks |
| `./dev bench` | [Idris vs. C benchmarks](bench/README.md) with stdout SHA-256 checks |

The [Bazel targets](BUILD.bazel) are under development. Use `./dev` above for the documented workflow.

---

## Explore the tree

- [`ARCHITECTURE.md`](ARCHITECTURE.md) — UOp execution contract, demand/guard rules, and proved-vs-assumed table
- [`TODO.md`](TODO.md) — four-wave architectural cutover contract and passing gates
- [`compiler/`](compiler/) — `checker/`, `front/`, `uop/{kernel,pipeline,emit,device,checks}/`
- [`runtime/rust/`](runtime/rust/) — static counted runtime, `frames.rs`, `reactor/`, `shard/`
- [`libs/idris-linear/`](libs/idris-linear/), [`libs/idris-array/`](libs/idris-array/), [`libs/idris-concurrency/`](libs/idris-concurrency/) — linear, array, and concurrency foundations used by the compiler itself
- [`libs/idris-ml/`](libs/idris-ml/), [`libs/idris-ml-cpu/`](libs/idris-ml-cpu/), [`libs/idris-ml-metal/`](libs/idris-ml-metal/) — U-Net specification, CPU reference, and Metal backend
- [`packages/idris2ts/`](packages/idris2ts/README.md) — TypeScript 7.1 + Effect 4 Wasm64 host
- [`packages/rust2idris/`](packages/rust2idris/README.md) — locked-Cargo typed Idris 2 importer
- [`workloads/async-postgres/`](workloads/async-postgres/README.md), [`workloads/resident_projection/`](workloads/resident_projection/) — end-to-end async I/O and GPU workloads
- [`bench/`](bench/README.md) — benchmark harness comparing Idris and C

## License

[0BSD](LICENSE). The [checker](compiler/checker/LICENSE), [JSON library](libs/idris-json/LICENSE), and [hole reporting](compiler/front/src/Front/Holes.idr) include code derived from Idris 2 under BSD-3-Clause. See [NOTICE](NOTICE) and [third-party licenses](LICENSES/).
