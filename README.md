<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

A self-hosting, whole-program compiler for a strict subset of Idris 2.

The type checker, optimizer and code generators are written in Idris 2. The
native compiler builds itself through LLVM 24. Two successive builds must
produce byte-identical executables, compiler IR and package trees.

Native programs use reference counting, in-place reuse and a statically
bounded native stack. They run without a tracing garbage collector or a Scheme
runtime.

[Quick start](#quick-start) · [Architecture](ARCHITECTURE.md) · [Qualification](QUALIFICATION.md) · [Targets](#targets) · [Libraries](#libraries--packages) · [Rust imports](#native-rust-imports) · [Wasm64](#wasm64-libraries)

## Quick start

Host prerequisites:

- **macOS:** Xcode Command Line Tools and GNU `coreutils` (`gtimeout`,
  `gsha256sum`, `gdate`, `gsort`, `gmv`; `lockf` ships with macOS).
- **Linux:** C and C++ compilers, glibc development files, kernel headers,
  `flock` (`util-linux`) and GNU `/usr/bin/time`.
- **Both:** Git, `m4`, `tar`, `unzip`, `curl`, `ccache`, `rustup`, Make,
  Python 3 and Node.js (`node`, required by `./dev test` and `./dev wasm-test`).

`./dev bootstrap` builds pinned CMake 4.5.1 and Ninja 1.13.2 from source, so
neither is needed on the host.

```sh
git submodule update --init
./dev doctor
./dev bootstrap
./dev self
```

`./dev bootstrap` installs the [pinned toolchain](toolchain.lock.json) in
`.toolchain/`: LLVM 24 (`clang` and `lld`, no MLIR), Idris 2, Chez Scheme,
CMake, Ninja, GMP, `snmalloc`, `simdutf`, `simdjson` and the pinned nightly
Rust toolchain. `./dev self` builds, verifies and publishes the native
compiler.

Save this as `Main.idr` in the checkout root (after `./dev self`):

```idris
module Main

import Array

main : IO ()
main = do
  let xs = Array.fromList [the Int 20, 22]
  printLn (xs !! [<0] + xs !! [<1])
```

```sh
tools/compile.sh -p idris-linear -p idris-array Main.idr app
./build/exec/app    # 42
```

[tools/compile.sh](tools/compile.sh) requires a published native build from
`./dev self` and uses the compiler, packages and runtime from that build. Pass
`--checked` to enable runtime checks for memory and ownership errors.

## Pipeline & architecture

| Stage | Implementation |
| --- | --- |
| [Type checker](compiler/checker/) | Idris 2 elaboration, linearity and totality checking, with a linear-array lexer/parser and flat-buffer TTC codecs. |
| [Frontend](compiler/front/src/Front/Lower/) | Erases proofs, specializes polymorphic functions and lowers typed terms to UOp. |
| [Optimizer](compiler/uop/src/UOp/Pass/Pipeline.idr) | Converts closures to tagged data and direct calls, fuses array operations, infers borrows and plans Perceus RC, reuse and stack frames. |
| [Code generation](compiler/uop/src/UOp/Emit/) | Pure Idris 2 emitters: LLVM IR for native CPU and Wasm64 via `idris-llvm`; Apple Metal, NVIDIA PTX and Google TPU StableHLO/Mosaic via `idris-llvm-device`. |
| [Runtime](runtime/rust/) | `#![no_std]` Rust runtime (`idris_rt.thin.o` ThinLTO fast paths plus static `snmalloc`, `simdutf` and GMP; TLS-free archive verified by `./dev check-archive`), providing counted cells, frame stacks, strings, arbitrary-precision arithmetic, I/O, worker threads and the I/O reactor. |

[UOp](compiler/uop/src/UOp/Op.idr) has 38 instruction families (hard cap 45).
Each region declares its arguments, orders its statements and ends with a
control transfer. [UOp/Arena.idr](compiler/uop/src/UOp/Arena.idr) verifies
graph structure, types, compilation phases, scope, dominance, purity and
linkage; [UOp/Pass/ExpandReuse.idr](compiler/uop/src/UOp/Pass/ExpandReuse.idr),
[UOp/Pass/Destination.idr](compiler/uop/src/UOp/Pass/Destination.idr) and
[UOp/Pass/FrameCredits.idr](compiler/uop/src/UOp/Pass/FrameCredits.idr) verify
ownership transfers, TRMC destinations and frame credits.

**Memory.** [Borrow inference](compiler/uop/src/UOp/Pass/Borrow.idr) lets a
callee read a value without taking another reference.
[Perceus](compiler/uop/src/UOp/Pass/Perceus.idr) inserts the remaining
reference count operations. When the last owner takes a constructor apart,
[reuse expansion](compiler/uop/src/UOp/Pass/ExpandReuse.idr) reuses its
storage for a compatible result while leaving shared values intact.

**Recursion.** Proper tail calls keep the native stack flat. Eligible tail
calls under constructors become [TRMC destination loops](compiler/uop/src/UOp/Pass/TailTrmc.idr)
that fill the result directly. Eligible non-tail recursive SCCs use a
statically verified bounded native-stack fast path (`nativeFastBudget = 64`
frames in [UOp/Pass/FrameCycles.idr](compiler/uop/src/UOp/Pass/FrameCycles.idr))
before spilling pending activations onto a separate contiguous LIFO frame stack
([UOp/Pass/FrameTransform.idr](compiler/uop/src/UOp/Pass/FrameTransform.idr)).
Native stack depth is computed at build time from LLVM `.stack_sizes` and
frame-size reports across the remaining call graph.

**Parallelism.** Explicit authenticated primitives in
[libs/idris-concurrency](libs/idris-concurrency/) express concurrent work:
`Concurrent.Parallel.mapChunks` runs order-preserving chunked list maps
lowered by [UOp/Pass/Ordered.idr](compiler/uop/src/UOp/Pass/Ordered.idr), and
`Concurrent.Sharded.at` performs home-addressed shard updates.
`Concurrent.Parallel.firstResult` runs sequentially on the owner and returns
the first diagnostic directly. The compiler itself uses
`Concurrent.Parallel.mapChunks` in `UOp.Arena.measures` and
`UOp.Pass.ExpandReuse.verifyModulePerceus`.

## Language & compiler guarantees

Idris evaluation is eager. Discarding a result still preserves any crash,
divergence or observable effect in the computation that produced it. The
compiler keeps the Idris meanings of `partial`, `covering` and `total`.

The frontend requires a closed set of runtime types and function alternatives.
Programs needing open-ended polymorphism, cyclic ownership or unproven
in-place updates are refused with a structured `unsupported` diagnostic giving
the construct, location, rule and guidance.

The middle end uses `%default total`. Its
[machine-checked proofs](compiler/uop/src/UOp/Proof/) cover properties of
memory operations, layouts, arithmetic and device schedules. The
[execution contract](ARCHITECTURE.md) documents the assumptions behind those
proofs and the remaining trust boundary in LLVM and the runtime;
[QUALIFICATION.md](QUALIFICATION.md) records full self-host verification and
empirical measurements.

## Self-hosting

Stock Idris 2 on Chez builds the seed. The seed builds stage 1, then each
native compiler builds the next stage from the same sources and an empty
package directory.

[The bootstrap driver](tools/self.sh) compares stages 2 and 3 byte for byte
across executables, serialized requests, installed packages and TTC trees.
Stage 3 then builds and runs a client using `idris-json`, builds the native
`dev` tool and checks the runtime archive before atomically switching
`build/self/native`. A failed build leaves the previous compiler in place.

```sh
./dev build          # Build the Chez-hosted compiler, packages and runtimes
./dev uop-check      # Run the UOp contract and proof checks
./dev devices        # Build the device backend packages (idris-llvm-device, idris-array-device)
./dev check-archive  # Verify the runtime archive is TLS-free and init-section-free
./dev test           # Run compiler, runtime, archive, package and Wasm64 suites
./dev wasm-test      # Run the freestanding Wasm64 library contract suite in Node
./dev self           # Rebuild, verify stage 2 == stage 3, and publish the native compiler
```

## Targets

| Target | Entry point | Output & status |
| --- | --- | --- |
| Apple Silicon | `idris-llvm` (LLVM) | ARM64 macOS PIE executable, 16 KiB pages, `libSystem` — executed in-tree. |
| ARM64 Linux | `idris-llvm` (LLVM) | Linux PIE executable, 4 KiB or 16 KiB pages, glibc — native on Linux; cross-compiled and verified objects on macOS. |
| x86-64 Linux | `idris-llvm` (LLVM) | Linux PIE executable, 4 KiB pages, AVX2/FMA/BMI2 (`zen3` default; `zen4`/`zen5`), startup baseline CPU probe exiting `126` on unsupported hosts, glibc — native on Linux; cross-compiled and verified objects on macOS. |
| [WebAssembly](#wasm64-libraries) | `idris-llvm` (LLVM) | Freestanding `wasm64-unknown-unknown` library with Memory64, `+simd128,+bulk-memory,+tail-call` and zero imports — executed in Node (`./dev wasm-test`). |
| Apple Metal | `idris-llvm-device` (`./dev devices`, `libs/idris-array-device`) | Compute shaders with 8×8×8 `simdgroup_matrix` and Metal 4.0 cooperative tensors — executed on macOS via `./dev metal-run` / `./dev contractions`. |
| NVIDIA PTX | `idris-llvm-device` (`./dev devices`, `libs/idris-array-device`) | Ampere `sm_86` (`m16n8k16`) and Blackwell `sm_120a`/`sm_100a` kernels — source emission plus optional `ptxas` checks via `./dev gpu-check`. |
| Google TPU | `idris-llvm-device` (`./dev devices`, `libs/idris-array-device`) | Plain-text StableHLO MLIR and Mosaic for `tpu-v6e`/`tpu-v7`, plus freestanding PJRT host bridge in [packages/device-hosts/Tpu/](packages/device-hosts/Tpu/) — source emission. |

The [resident projection workload](workloads/resident_projection/README.md)
runs typed array operations on CPU or Metal and emits PTX or StableHLO. The
[async PostgreSQL workload](workloads/async-postgres/README.md) exercises
owner-polled Rust futures over a live Unix socket with credit-bounded row
pulls.

## Libraries & packages

**Libraries (`libs/`):**

- [idris-linear](libs/idris-linear/) — linear lists, naturals, notation and string iterators.
- [idris-array](libs/idris-array/) — shape-indexed arrays, `Array.ML` views/sessions, linear arrays/vectors/bytes/parsers and rank-2 `Linear.ST`.
- [idris-array-device](libs/idris-array-device/) — typed array views lowered to verified CPU, Metal, PTX and TPU kernels.
- [idris-concurrency](libs/idris-concurrency/) — scoped tasks, linear permits, `Concurrent.Parallel` (`mapChunks`, `firstResult`) and `Concurrent.Sharded`.
- [idris-hash](libs/idris-hash/) — XXH3 hashing and linear Robin Hood hash tables.
- [idris-json](libs/idris-json/) — total JSON values, bounded lexer, parser and renderer (BSD-3-Clause, derived from Idris 2).
- [idris-test](libs/idris-test/) — dependently-typed search, swarm, stateful and interleaving property testing.

**Packages (`packages/`):**

- [rust2idris](packages/rust2idris/) — typed Rust-to-Idris binding generator and verified LLVM bitcode packager.
- [idris2ts](packages/idris2ts/) — TypeScript 7.1 content mapper and scoped Effect 4 host for Wasm64 libraries.
- [device-hosts](packages/device-hosts/) — native Metal runner (`Ml/`) and freestanding TPU PJRT bridge (`Tpu/`).

### Native Rust imports

[Rust2Idris](packages/rust2idris/README.md) generates Idris bindings and
LLVM bitcode from locked Cargo projects. The compiler verifies that the
bindings and linked archive agree on calling convention, frame bounds and
ownership.

After `./dev self`, build `rust2idris` offline against the pinned toolchain
and run the [timer client](packages/rust2idris/examples/wake/Main.idr) from
the checkout root:

```sh
sh -eu <<'SH'
root=$(pwd -P)
. "$root/tools/toolchain.sh"
use_native_compiler
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export RUSTUP_HOME="$toolchain/rustup" CARGO_HOME="$toolchain/cargo"
export RUSTC="$(project_rustc)" LLVM_BIN="$toolchain/llvm/bin"
export CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$work/cargo"
export PATH="${RUSTC%/*}:$LLVM_BIN:$PATH"
cargo build --manifest-path packages/rust2idris/Cargo.toml --locked --offline
export PATH="$CARGO_TARGET_DIR/debug:$PATH"
example=packages/rust2idris/examples/wake
rust2idris generate --host native --manifest "$example/project/RustImports.toml" --out "$work/timers"
tools/compile.sh --checked --rust-package "$work/timers" "$example/Main.idr" wake
"$example/build/exec/wake"
SH
```

Expected output: `pending`, `-7`, `42`, `cancelled`.

### Wasm64 libraries

After `./dev self`, save this module as `Casting.idr` at the checkout root:

```idris
module Casting

public export
decimal : String -> Double
decimal text = cast text
```

```sh
sh -eu <<'SH'
root=$(pwd -P)
. "$root/tools/toolchain.sh"
use_native_compiler
mkdir -p build
"$idris_llvm" --prefix "$checkout_prefix" --target wasm64-unknown-unknown \
  --source-dir "$PWD" --total --library Casting.idr -o build/Casting.idr.wasm
SH
```

Each instance handles one synchronous call at a time. The host copies the
result before `end` reclaims the call's memory.
[idris2ts](packages/idris2ts/README.md) provides a TypeScript 7.1 content
mapper and scoped Effect 4 host.

## Running benchmarks

The [benchmark suite](bench/README.md) contains 34 programs (10 official, 24
unofficial) with Idris, C and Rust implementations. Run `./dev self` before
benchmarking `idris-llvm` or `c`. The runner checks outputs against C, records
peak physical footprint on macOS and peak RSS on Linux, and writes
`results.json` and `report.html` under `build/bench` (or the directory passed
to `--record DIR`).

```sh
./dev bench --compilers idris-llvm,c --runs 3 fib tak qsort
```

## License

`idris-llvm` is released under [0BSD](LICENSE).

Code derived from Idris 2 is distributed under its BSD-3-Clause license:
`compiler/checker/` ([`compiler/checker/LICENSE`](compiler/checker/LICENSE)),
`libs/idris-json/` ([`libs/idris-json/LICENSE`](libs/idris-json/LICENSE)) and
[`compiler/front/src/Front/Holes.idr`](compiler/front/src/Front/Holes.idr).
Full license texts and third-party component attribution are in
[`NOTICE`](NOTICE) and [`LICENSES/`](LICENSES/).
