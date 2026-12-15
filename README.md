<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

*Sub-zero cost abstractions: what you prove, you don't pay for.*

`idris-llvm` is a whole-program compiler from a strict monomorphic subset of
Idris 2 straight to native CPU (ARM64 Apple Silicon, ARM64 Linux, x86-64 Zen
3/Linux) and GPU (Apple Metal, NVIDIA PTX) code through a closed 38-op
`UOp` IR, a `%default total` pure-Idris middle-end, and LLVM 24
(`clang` / `lld` + LTO).

No garbage collector. No silent boxing fallback. Zero `believe_me` in the
compiler.

## Pipeline & Architecture

[The UOp execution contract](ARCHITECTURE.md) explains the instruction changes,
the graph and ownership checks, worker admission and the scope of the proofs.

```text
Idris 2 Source (.idr)
  │
  ▼  compiler/checker/   QTT dependent type checker (linear-array parser, flat TTC)
  ▼  compiler/front/     Monomorphization, QTT erasure, TT -> UOp
  │
  ▼  compiler/uop/       Closed 38-op scoped-region UOp IR (%default total Idris 2)
       Pass/             Layout, defunc, Miné DBM zones, array fusion / Rangeify,
                         borrow inference, Perceus RC, FBIP reuse, static promotion,
                         TRMC destination loops, headerless LIFO frame stacks
       Proof/            Mechanized soundness proofs (Memory, Layout, TensorCore, Algebra)
       Schedule/         Proof-carrying roofline tensor scheduler (CPU + GPU)
       Emit/             Pure-Idris 2 LLVM 24, Apple Metal, NVIDIA PTX, and TPU emitters
  │
  ▼  runtime/ + lld      Rust primitives, reference counting, frames and shard workers
Native PIE Binary (arm64-darwin, arm64-linux 4K/16K, x86_64-linux) & GPU Kernels (Metal, PTX)
```

### Subsystems

- **`compiler/checker/`** — Quantitative Type Theory (QTT) dependent type
  checker derived from Idris 2 with attribution, upgraded with a **10.74×
  faster** linear-array lexer/parser (`23.5s -> 2.18s`, 0 AST diffs across 271
  modules), flat-buffer TTC binary codecs, bit-parallel size-change termination
  checking, and open-addressed identifier interning.
- **`compiler/front/`** — Monomorphization and `TT -> UOp` lowering
  performing QTT erasure, closed-sum specialization,
  defunctionalization, and primitive fast paths (`ArrayBuild`, `NatDivNZ`,
  `Linear.ST`).
- **`compiler/uop/`** — Closed 38-op scoped-region `UOp` IR with
  versioned binary codecs, textual IR output and a `%default total`
  pure-Idris middle-end (Perceus reference counting, FBIP in-place cell reuse,
  borrow inference, static promotion, TRMC destination loops, headerless LIFO
  frame stacks, flow-sensitive Miné DBM zones, and array fusion / Rangeify),
  mechanized compiler proofs (`UOp.Proof.*`), a proof-carrying roofline
  tensor scheduler (`UOp.Schedule.*`), and 100% pure-Idris 2 emitters
  (`UOp.Emit.*`) targeting LLVM 24 (`clang` O3 + LTO + `lld`), Apple Metal,
  NVIDIA PTX (`sm_86`), and TPU.
- **`libs/`** — Two-host standard libraries (`idris-array`, `idris-linear`,
  `idris-hash`, `idris-json`), including rank-2 region-scoped `Linear.ST`
  (`STRef`, `STArray`, `STVec`, `STTable`, `STBitSet`, zero-copy `Borrow`)
  for stock Idris 2 and `idris-llvm`.
- **`runtime/`** — One Rust workspace supplies the native and Wasm64 archives.
  Native programs use one `snmalloc` heap, GMP and `simdutf`. Each Wasm64 call
  owns a region of linear memory. Both targets share counted cells, frame
  stacks, string builders and Rust Ryū formatting. Native executables draw
  shard workers and the asynchronous I/O reactor from `libidris_rt.a` on
  demand. The checked native build instruments the same code in
  `libidris_rt_checked.a`.

## Language & Compiler Guarantees

- **Strict subset of Idris 2, never a contradiction.** Every accepted program
  has upstream Idris 2 semantics (eager evaluation; `partial`, `covering`,
  `total`, `%default`, and `--total` preserve upstream meaning). Megamorphic
  or unsupported constructs are refused up front by total analyses with a
  structured 4-field `unsupported` diagnostic (`what`, `where`, `why`,
  `guidance`) — never silently boxed and never dependent on optimizer luck.
- **QTT and erased-premise soundness.** Totality eliminates divergence
  (`mustprogress`) while preserving crash semantics. An erased quantity-0 proof
  (`LT`, `LTE`, `Fin`, `Equal`, `Void`) licenses bounds or branch elimination
  *only* when its transitive `refersTo` closure is total, covering, strictly
  positive, and escape-hatch-free; otherwise it states nothing (never UB).
- **Reference counting and reuse.** Perceus infers borrows and the compiler
  recycles unique allocations in place. A counted constructor keeps its full
  32-bit tag for its lifetime. Pattern matching, reset and release use the
  same tag. Directly recursive sums and mutually recursive sums release
  children with tail calls. Each pending sibling needs a 16-byte frame for
  the cell and its release function. A single spine needs no sibling frames.
  The checked native runtime keeps allocation state in a separate word and
  reports counted cells still live on normal exit.
- **Statically bounded native stacks, proper tail calls, and TRMC.** Tail calls
  compile via `tailcc`/`musttail` with zero stack growth; tail-recursive-modulo-cons
  self-calls become destination loops; non-tail recursive cycles run on
  headerless, linkless contiguous LIFO frame stacks. Acyclic native stack depth
  is bounded at build time from LLVM `DiagnosticInfoStackSize`.
- **Mechanized compiler proofs (`UOp.Proof.*`).** Checked under `--total` with
  zero escape hatches:
  - `UOp.Proof.Memory` — Perceus `dup`/`drop` cancellation, FBIP zero-net-alloc
    reuse, unique drop deallocation, erased-premise trust boundaries, and
    the exclusion of constructors, reference-count changes and heap projections
    from hash-consing.
  - `UOp.Proof.Layout` — Small-tag, null, and guard-page niche disjointness
    from aligned raw heap addresses and DMP partition ordering.
  - `UOp.Proof.TensorCore` — Exact fragment bijections for Apple Metal 8×8×8
    and NVIDIA Ampere `sm_86` 16×8×16 tensor cores, K-lockstep coverage, and
    bank-free XOR shared-memory swizzle injectivity.
  - `UOp.Proof.Algebra` — Branchless comparison, min/max, and UTF-8 byte-length
    equivalence plus Miné DBM triangle inequality and bounds soundness.
- **Two compiler hosts.** Stock Idris 2 on Chez builds the seed.
  One native executable then rebuilds the checker, frontend, pipeline and emitter.

## Verified Results & Benchmarks

### Correctness

`./dev test` runs `./dev uop-check` and uses the Chez-hosted compiler
to check refusal diagnostics and run native programs linked with
`libidris_rt_checked.a`. Expected refusals count as passes when the compiler
exits with code 3 and the diagnostic matches. Failures and timeouts fail
the suite. Entries reported as unsupported are counted separately and do
not fail the command.

`./dev self` freezes the source files declared by each package manifest.
Each stage starts with an empty package directory. The previous compiler
builds the prelude, base and the remaining packages in dependency order
before compiling the next executable. Stages 2 and 3 must agree byte for
byte on the executable, serialized module, local TTCs, installed package
metadata and every installed TTC.

### CPU & Compiler Performance

| Benchmark / Subsystem | Result | Mechanism |
| --- | --- | --- |
| Linear-array lexer & parser (`compiler/checker/`) | **10.74×** faster (`23.5s -> 2.18s`) | Flat DFA token tape & linear cursor; 0 AST diffs across 271 modules |
| `qsort` | **7.1×** faster | `GuardNonZero` elimination + inline BigInt `div`/`mod` lowering |
| `spectral-norm-linear` | **16×** faster | Closure specialization + flat slot loops (0 frame-stack `__fr` symbols across `libs/`) |
| Scalar & SIMD codegen | 4–5 instr ARM64 BigInt ops | Branchless BigInt/UTF-8, 4× unrolled NEON (`apple-m6`), 256-bit AVX2 (`zen3`) |

### GPU kernels

The [resident projection workload](workloads/resident_projection/README.md)
runs an ordinary array operation on CPU or Metal and emits PTX or StableHLO.
Pass generated `.metal` and `.ptx` files to `./dev gpu-check` to inspect the
kernel contracts. Run `./dev contractions --warmups 1 --runs 3` on macOS
to execute supported Metal kernels and check their numerical results.
The report distinguishes kernels emitted for newer hardware.

## Targets

All target microarchitecture profiles live once in `UOp.TargetProofs`.
Native binaries link only the OS C library (`libSystem` or `glibc`)
dynamically and everything else statically.

| Target | Triple | Backend | Highlights |
| --- | --- | --- | --- |
| Apple Silicon (`apple-host`, `apple-m6`) | `aarch64-apple-darwin` | LLVM 24 + `lld` | 16 KiB pages, PIE on `libSystem`, DMP-friendly raw pointers, NEON/SME |
| ARM64 Linux (16K / 4K) | `aarch64-unknown-linux-gnu` | LLVM 24 + `lld` | 16 KiB & 4 KiB page profiles, PIE on `glibc`, NEON |
| x86-64 Linux (`zen3`) | `x86_64-unknown-linux-gnu` | LLVM 24 + `lld` | 4 KiB pages, 256-bit AVX2 + FMA + BMI2, PIE on `glibc` |
| WebAssembly | `wasm64-unknown-unknown` | LLVM 24 + `wasm-ld` | Freestanding libraries, Memory64, SIMD128 and tail calls |
| Apple Metal (`metal-m6`) | `air64-apple-macos` | Metal 3.2 | 8×8×8 simdgroup MMA, unified memory, 32 KiB threadgroup SRAM |
| NVIDIA PTX (`ptx-sm86`) | `nvptx64-nvidia-cuda` | PTX 8.0 (`sm_86`) | 16×8×16 tensor-core MMA, `cp.async`, 100 KiB shared SRAM |

## Quick Start

Install Xcode Command Line Tools on macOS, or C and C++ compilers, glibc
development files and kernel headers on Linux. Run `./dev doctor` to check the host.
Bootstrap uses Git, m4, tar, curl, GNU coreutils, ccache and rustup.
Upstream projects still need their own build tools, including Make for
Idris 2 and CMake, Ninja and Python for LLVM.

`./dev bootstrap` installs the pinned toolchain under `.toolchain/`.
[dev.ipkg](tools/idris/dev.ipkg) builds the project driver with that
Idris compiler. It asks Idris to read each package manifest, builds and
installs packages with the compiler, and calls the pinned native tools for
Rust and linking. The project build and test commands use Idris. Until the first publication, the launcher builds the same tool with stock Idris 2. `./dev self` always starts from the current sources.

```sh
git submodule update --init
./dev bootstrap
./dev self        # Build, verify and publish the native compiler
```

After stages 2 and 3 agree, the stage 3 compiler builds a client using
`idris-json`. The build runs it and checks the LLVM revision against
`toolchain.lock.json` before publishing. The same compiler builds the native `dev` tool and runs its archive check. The build then updates `build/self/native` atomically.
A failed run leaves the previous publication in place. `tools/compile.sh`
uses the published compiler, package prefix and runtime archives and requires
a matching lock file. Rerun `./dev self` to publish compiler, package or
runtime changes.

Save this program as `Main.idr` in the checkout.

```idris
module Main

import Array

main : IO ()
main = do
  let xs = Array.fromList [the Int 20, 22]
  printLn (xs !! [<0] + xs !! [<1])
```

Compile it with both packages on the search path. The executable prints
`42` and lives under the source directory.

```sh
tools/compile.sh -p idris-linear -p idris-array Main.idr app
./build/exec/app
```

For development, `./dev compiler` and `./dev build` publish the hosted
compiler, both package prefixes and the native and Wasm64 runtimes together.
Resolve `build/hosted/current` once before using these files directly.

```sh
hosted=$(cd build/hosted/current && pwd -P)
export IDRIS_LLVM_ROOT="$PWD" IDRIS_LLVM_RUNTIME_DIR="$hosted/runtime"
"$hosted/exec/idris-llvm" --prefix "$hosted/prefix" Main.idr -o app
```

The stock compiler's packages live under `$hosted/host`. Device packages and
proof builds have separate links, `build/hosted/devices` and
`build/hosted/proofs`. Older generations remain available to running commands.
Remove an unreferenced generation only when its readers have finished.

Run `./dev test` for the UOp proofs, native archive checks, Wasm64 tests
and checked native suite. `./dev uop-check` and `./dev wasm-test` also run
their respective checks individually. Node loads the Wasm64 modules and
returns raw results to the Idris driver for verification.

### Native Rust imports

Build [Rust2Idris](packages/rust2idris/README.md) and put its executable
on `PATH`. For example, from the repository root, generate the timer binding
and run its Idris client.

```sh
work=$(mktemp -d)
example=packages/rust2idris/examples/wake
rust2idris generate --host native --manifest "$example/project/RustImports.toml" --out "$work/timers"
tools/compile.sh --checked --rust-package "$work/timers" "$example/Main.idr" wake
"$example/build/exec/wake"
```

The frontend checks the generated Idris package in the caller's build
directory. The LLVM driver verifies the artifact receipt and resolves
each primitive against the same contract. Repeat `--rust-package` for
each imported package.

The timer client demonstrates a pending poll, a self-wake, a timed wait
and cancellation. One thread owns polling and cleanup. A scoped task
returns a receipt before its result can leave the scope. A synchronous
import can borrow a bounded buffer until it returns. An asynchronous
import must own its inputs.

### Wasm64 libraries

An Idris library exports concrete functions from an ordinary module.
The frontend checks the current editor buffer using `--interface` and
returns a binary IDRC description with source locations. `--library`
specializes the same signatures and packages them with the compiled UOp
graphs. The emitter checks each operation against the selected layouts,
then embeds the release description in the Wasm module. Source locations,
dependency paths and editor diagnostics stay out of its digest.

For example, save this module as `Casting.idr` at the checkout root.

```idris
module Casting

public export
decimal : String -> Double
decimal text = cast text
```

After `./dev self`, use the published compiler and its library prefix.

```sh
sh -eu <<'SH'
root=$(pwd -P)
. tools/toolchain.sh
use_native_compiler
"$idris_llvm" --prefix "$checkout_prefix" --target wasm64-unknown-unknown \
  --source-dir "$PWD" --total --library Casting.idr -o build/Casting.idr.wasm
SH
```

Each instance runs one synchronous call at a time. The host copies the
result before `end` reclaims the call's memory. A trap invalidates the
instance. Use `Linear.Packed` from `idris-array` for immutable binary inputs
with a bounded cursor.

### Running Benchmarks

`bench/` contains 34 CPU benchmarks paired with C `-O3` and Rust across five
suites: numeric Prelude programs (`ack`, `collatz`, `fib`, `harmonic`,
`mandelbrot-count`, `tak`), Computer Language Benchmarks Game ports (including
typed-array `fannkuch-linear` and `spectral-norm-linear`), Perceus / Counting
Immutable Beans workloads (`rbtree`, `rbtree-ck`, `cfold`, `deriv`, `nqueens`,
`binary-trees`, `qsort`, `unionfind`), and JSON/expression parsers (`json-hand`,
`json-comb`, `json-linear`, `json-bytes`).

```sh
./dev bench --compilers idris-llvm,c --runs 3 fib tak qsort
./dev bench --record build/results/local
```

The [benchmark guide](bench/README.md) describes the 34 programs, inputs
and compiler flags. When C is selected, the runner verifies byte counts and
SHA-256 digests against its output before reporting a successful comparison.

## Repository Layout

| Path | Description |
| --- | --- |
| `compiler/checker/` | QTT dependent type checker (linear-array parser, flat TTC, size-change termination) |
| `compiler/front/` | Monomorphization and `TT -> UOp` lowering |
| `compiler/uop/` | 38-op `UOp` IR, `%default total` middle-end passes, `UOp.Proof.*`, `UOp.Schedule.*`, `UOp.Emit.*` |
| `libs/` | Two-host standard libraries (`idris-array` + `Linear.ST`, `idris-linear`, `idris-hash`, `idris-json`) |
| `packages/rust2idris/` | Rust signature extraction, Idris bindings and native bitcode generation |
| `runtime/rust/` | Shared freestanding runtime, native entry point, shard pool, I/O reactor and host job runner |
| `runtime/rust/wasm/` | Wasm64 linear memory, integer operations and host boundary |
| `tools/runtime-libs/` | Native C++ dependencies installed by bootstrap as `libidris_deps.a` |
| `packages/device-hosts/` | Static Metal and PJRT host libraries |
| `bench/` | 34 paired CPU benchmarks and array examples |
| `tests/` | Contract tests, structured `unsupported` refusal suites, runtime & upstream tests |
| `tools/` | Reproducible toolchain bootstrap (`bootstrap.sh`), license & pin verifiers, test runner |
| `upstream/` | Minimal upstream patch quilt and reproducers for pinned dependencies |
| `third_party/` | Unmodified pinned upstream submodules (`toolchain.lock.json`) |

## License

`idris-llvm` is released under [0BSD](LICENSE).

`compiler/checker/` is derived from Idris 2 and distributed under its
[BSD-3-Clause license](compiler/checker/LICENSE). Full license texts and
third-party component attribution are in [`NOTICE`](NOTICE) and [`LICENSES/`](LICENSES/).
