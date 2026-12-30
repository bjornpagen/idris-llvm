<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

**Dependent types and linear ownership, compiled like a systems language — with a closed 38-op IR, no GC, no MLIR, no GMP, and no runtime proofs.**

Write invariants in Idris 2 types, prove them once at compile time, erase every proof to zero bytes, and emit native LLVM 24 binaries, freestanding zero-import Wasm64 libraries, Apple Metal kernels, or NVIDIA Blackwell PTX — all from a `%default total` compiler written in Idris 2 itself.

No tracing garbage collector. No Chez Scheme at runtime. No MLIR C++ tree, no TableGen, no ODS. No LGPL/GPL runtime dependencies — 100% permissive (`0BSD`, `BSD-3-Clause`, `MIT`).

---

## Why should anyone care?

Systems and ML compilers usually force a three-way trade-off:

- **C, Rust, and Zig** give you flat memory, predictable stacks, and real hardware control — but push length proofs, index bounds, state-machine protocols, and kernel legality onto runtime checks or human discipline.
- **Idris, Lean, and Haskell** let you express those invariants in the type system — but historically ship behind a tracing GC, Scheme/C runtime, boxed polymorphism, or unpredictable allocation.
- **MLIR, TVM, and XLA** target CPUs and GPUs — at the cost of hundreds of thousands of lines of C++, sprawling dialects, TableGen/ODS machinery, and brittle pass contracts.

`idris-llvm` bets that all three problems have the same root cause: **losing facts too early and duplicating representations across passes**.

If the compiler keeps the facts established by Quantitative Type Theory (QTT), lowers directly into one tiny closed **38-op Scoped-Region UOp IR** (hard cap ≤ 45), and runs total Idris 2 passes over it, the architecture pays off everywhere at once:

| Big Win | How `idris-llvm` achieves it |
| --- | --- |
| **Proofs cost zero bytes** | Quantity-`0` arguments vanish before codegen. Erased premises (`LT`, `LTE`, `Fin`, `Equal`, `Void`) are trusted **only** when their transitive `refersTo` closure is total, covering, strictly positive, and escape-hatch-free. A general Theocharis–Brady `CertifiedRep` bridge lets libraries supply zero-cost physical carriers without compiler hardcoding. |
| **5-layout data compiler** | Algebraic types compile to five orthogonal physical layouts: `Zero`, `ScalarBits` (bit-packed pure enums with zero RC), `InlineUnion` (value structs up to 32 bytes / 4 fields with per-slot ownership), `NullablePtr`, and `HeapCell`. `Either Error a` unboxes across distinct `Left`/`Right` keys with zero heap cell and zero `sret`, and single-field wrappers forward unboxed directly. |
| **Zero-GMP `Nat` / `Integer` & register loops** | Unified `0`-tagged `2x` immediates (`0` is `0x0`, `(a \| b) & 1 == 0` dual-small check, inline LLVM `sadd`/`ssub`/`smul.with.overflow.i64` with `#[cold]` slow fallbacks). Pre-Perceus `SmallNat` unboxing turns proven-bounded `Nat` loops (`Fin`, `String.length`, bounded countdowns) into pure `i64` register loops with zero RC and zero tag checks. Overflow arithmetic runs in a compact `0BSD` Rust + hand-tuned `aarch64`/`x86_64` inline-assembly limb engine verified bit-for-bit against a minimal scalar reference across an exhaustive 4-layer suite with planted mutants. |
| **Zero-GC counted memory** | [Borrow inference](compiler/uop/pipeline/UOp/Pass/Borrow.idr) + [Perceus](compiler/uop/pipeline/UOp/Pass/Perceus.idr) + [FBIP reuse](compiler/uop/pipeline/UOp/Pass/ExpandReuse.idr) + [destination-passing TRMC](compiler/uop/pipeline/UOp/Pass/Destination.idr). Raw, untagged heap pointers (Apple Silicon DMP friendly). Reference cycles (`knots`) and unproven `in_place` claims on quantity-`1` parameters (`uniqueness`) are refused at compile time. |
| **Statically bounded stacks** | Tail calls (`tailcc`/`musttail`) never grow the stack. Eligible recursion stays on the native stack within a verified 192-frame budget before spilling to headerless, linkless contiguous LIFO frame stacks ([`runtime/rust/frames.rs`](runtime/rust/frames.rs)). Acyclic native stack depth is verified from LLVM `.stack_sizes` and frame-size reports. |
| **One tiny IR, one rewrite engine** | 38 instruction families in [UOp.Op](compiler/uop/kernel/UOp/Op.idr) strictly separate pure values from ordered statements (eager crashes are never silently erased or reordered). Sparse interval bounds, dominator path-condition refinement, barrier-aware CSE, constructor/switch folding, and `SmallNat` unboxing share one engine ([`UOp.Pass.Rewrite.Engine`](compiler/uop/pipeline/UOp/Pass/Rewrite/Engine.idr)). Mechanical token and error-typing ceilings are enforced by [UOp.BoundsCheck](compiler/uop/checks/UOp/BoundsCheck.idr). |
| **Bitcode-first `rustc`-certified FFI** | [`rust2idris`](packages/rust2idris/README.md) derives typed Idris 2 signatures, lifetimes, and ABI checks straight from locked Cargo crates (`idris_rt.r2i`) over one fluent ThinLTO bitcode boundary spanning native and freestanding Wasm64 — keeping the compiler kernel to a handful of core primitives. |
| **High-throughput elaborator** | Dense mutable `MetaEntry` storage with a compact undo trail, unboxed de Bruijn levels, fused single-pass `rename` with pruning, memoized `VGlue` with optimistic structural `approxConv`, and boundary QTT admission. |
| **Monomorphic by construction** | Bounded polymorphism compiles via specialization, closed sums, and defunctionalization. Megamorphic constructs fail with a structured 4-field `unsupported` error (`what`, `where`, `why`, `guidance`) — never silently boxed. |
| **Strict-host runtime discipline** | Tiny static Rust runtime (`snmalloc`, `simdutf`, `simdjson`, `0BSD` limbs) commits nothing before use and starts under `vm.overcommit_memory=2` and tight `ulimit -v`, with explicit Unix exit codes (`0`, `n`, `1` crash, `111` OOM, `126` unsupported CPU/page, `SIGABRT` internal error). |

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

1. **Check** ([`compiler/checker/src/Core/`](compiler/checker/src/Core/)) — elaborates source using a flat `MetaEntry` store, unboxed de Bruijn levels, fused `rename`, and memoized `VGlue`; enforces QTT usage counts (`0`/`1`/`ω`), positivity, coverage, and totality.
2. **Lower & erase** ([`compiler/front/src/Front/Lower/`](compiler/front/src/Front/Lower/)) — erases irrelevant arguments, specializes calls, applies `CertifiedRep` encodings, and emits closed-sum **UOp** graphs of typed regions, ordered statements, and explicit exits.
3. **Admit & optimize** ([`compiler/uop/kernel/UOp/Arena.idr`](compiler/uop/kernel/UOp/Arena.idr), [`compiler/uop/pipeline/UOp/Pass/Pipeline.idr`](compiler/uop/pipeline/UOp/Pass/Pipeline.idr)) — verifies types, scope, phase, dominance, and linkage; runs the unified rewrite + `SmallNat` engine; plans borrows, Perceus retains/releases, FBIP reuse, destination loops, 5-layout sum representations, and bounded native + LIFO spill frames. Unchanged bodies retain their verified `CheckedBody` across edits via `DeltaRow` evidence.
4. **Emit & link** ([`compiler/uop/emit/UOp/Emit/`](compiler/uop/emit/UOp/Emit/), [`compiler/uop/device/`](compiler/uop/device/)) — emits LLVM 24 IR (with ThinLTO + `lld`), freestanding Wasm64, Apple Metal, or NVIDIA PTX, linking statically against everything except the OS C library (`libSystem` / `glibc`).

An arbitrary unverified graph carries no permission to emit: emission requires the admitted source and its matching transformation evidence.

---

## Targets and real workloads

| Target | Highlights |
| --- | --- |
| **Native CPU (LLVM 24)** | ARM64 macOS (16 KiB pages), ARM64 Linux (4 KiB / 16 KiB pages), and x86-64 Linux (4 KiB pages, AVX2/FMA/BMI2 `zen3`/`zen4`/`zen5`). Static linking + ThinLTO + `lld`, `0BSD` `asm!` arbitrary-precision limbs, zero GMP. |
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

[Bootstrap](tools/bootstrap.sh) builds the [pinned toolchain](toolchain.lock.json) under `.toolchain/` (LLVM 24 with `clang;lld` only, Chez Scheme, stock Idris 2, `snmalloc`, `simdutf`, `simdjson`, and pinned nightly Rust) without touching global compilers or shell configs. The second command builds the Chez-hosted compiler, runtime, and packages.

To run the `dot` example above using the hosted build:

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
| `./dev check-archive` | Runtime archive integrity across all targets |
| `./dev test --filter hello` | One [small program](tests/hello/) with the checked runtime |
| `./dev test` | Full contract suite (checked + release runtimes), including exhaustive `0BSD` limb checks |
| `./dev wasm-test` | Freestanding Wasm64 library contracts in Node.js |
| `./dev devices` | Device packages and their dependencies |
| `./dev self` | Native bootstrap, stage parity, and client checks |
| `./dev bench` | [Idris vs. C benchmarks](bench/README.md) with stdout SHA-256 checks |

---

## Explore the tree

- [`ARCHITECTURE.md`](ARCHITECTURE.md) — UOp execution contract, demand/guard rules, and proved-vs-assumed table
- [`compiler/`](compiler/) — `checker/`, `front/`, `uop/{kernel,pipeline,emit,device,checks}/`
- [`runtime/rust/`](runtime/rust/) — static counted runtime, `numeric/limbs.rs` (`0BSD` `asm!`), `frames.rs`, `reactor/`, `shard/`
- [`libs/idris-linear/`](libs/idris-linear/), [`libs/idris-array/`](libs/idris-array/), [`libs/idris-concurrency/`](libs/idris-concurrency/) — linear, array, and concurrency foundations used by the compiler itself
- [`libs/idris-ml/`](libs/idris-ml/), [`libs/idris-ml-cpu/`](libs/idris-ml-cpu/), [`libs/idris-ml-metal/`](libs/idris-ml-metal/) — U-Net specification, CPU reference, and Metal backend
- [`packages/idris2ts/`](packages/idris2ts/README.md) — TypeScript 7.1 + Effect 4 Wasm64 host
- [`packages/rust2idris/`](packages/rust2idris/README.md) — locked-Cargo typed Idris 2 importer
- [`workloads/async-postgres/`](workloads/async-postgres/README.md), [`workloads/resident_projection/`](workloads/resident_projection/) — end-to-end async I/O and GPU workloads
- [`bench/`](bench/README.md) — Idris vs. C and elaborator benchmark harnesses

## License

[0BSD](LICENSE). Zero LGPL/GPL runtime dependencies. The [checker](compiler/checker/LICENSE) includes code derived from Idris 2, `elaboration-zoo`, and `smalltt` under BSD-3-Clause / MIT; the [JSON library](libs/idris-json/LICENSE) and [hole reporting](compiler/front/src/Front/Holes.idr) include code derived from Idris 2 under BSD-3-Clause; `bench/elaborator/` includes verbatim MIT benchmark ports. See [NOTICE](NOTICE) and [third-party licenses](LICENSES/).
