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

[Quick start](#quick-start) · [Architecture](ARCHITECTURE.md) · [Targets](#targets) · [Libraries](#libraries--packages) · [Rust imports](#native-rust-imports) · [Wasm64](#wasm64-libraries)

## Quick start

Host prerequisites:

- **macOS:** Xcode Command Line Tools and GNU `coreutils` (`gtimeout`,
  `gsha256sum`, `gdate`, `gsort`, `gmv`; `lockf` ships with macOS).
- **Linux:** C and C++ compilers, glibc development files, kernel headers,
  `flock` (`util-linux`) and GNU `/usr/bin/time`.
- **Both:** Git, `m4`, `tar`, `unzip`, `curl`, `ccache`, `rustup`, Make,
  Python 3 and Node.js 26 (`node`, whose V8 loads Memory64 tables, required by `./dev test` and `./dev wasm-test`).

```sh
git submodule update --init
./dev doctor
./dev bootstrap
./dev self
```

`./dev bootstrap` builds the [pinned toolchain](toolchain.lock.json) in
`.toolchain/`, its own CMake and Ninja included. `./dev self` builds, verifies
and publishes the native compiler.

Save this as `Main.idr` in the checkout root (after `./dev self`):

```idris
module Main

main : IO ()
main = printLn (foldl (+) 0 [the Int 20, 22])
```

```sh
tools/compile.sh --tool-processes=1 Main.idr app
./build/exec/app    # 42
```

[tools/compile.sh](tools/compile.sh) uses the compiler, packages and runtime
that `./dev self` published. `--tool-processes=N` is required. It is the number
of tool processes and linker threads the build may use. `-p PKG` adds a package
and `--checked` enables runtime checks for memory and ownership errors.

## Pipeline & architecture

| Stage | Implementation |
| --- | --- |
| [Type checker](compiler/checker/) | Idris 2 elaboration, linearity and totality checking. |
| [Frontend](compiler/front/src/Front/Lower/) | Erases proofs, specializes polymorphic functions and lowers typed terms to UOp. |
| [Optimizer](compiler/uop/src/UOp/Pass/Pipeline.idr) | Converts closures to tagged data and direct calls, fuses array operations, infers borrows and plans Perceus RC, reuse and stack frames. |
| [Code generation](compiler/uop/src/UOp/Emit/) | Pure Idris 2 emitters produce LLVM IR for native CPU and Wasm64 via `idris-llvm` and Apple Metal and NVIDIA PTX via `idris-llvm-device`. |
| [Runtime](runtime/rust/) | `#![no_std]` Rust: counted cells, frame stacks, strings, arbitrary-precision arithmetic, I/O, worker threads and the I/O reactor. |

The [execution contract](ARCHITECTURE.md) explains the instruction set, what
each stage checks, memory reuse, the bounded stack and foreign calls.

## Language & compiler guarantees

Idris evaluation is eager. Discarding a result still preserves any crash,
divergence or observable effect in the computation that produced it. The
compiler keeps the Idris meanings of `partial`, `covering` and `total`.

The frontend requires a closed set of runtime types and function alternatives.
Programs needing open-ended polymorphism, cyclic ownership or unproven
in-place updates are refused with a structured `unsupported` diagnostic giving
the construct, location, rule and guidance.

The middle end uses `%default total`. Its
[machine-checked proofs](compiler/uop/src/UOp/Proof/) cover layouts,
device targets, tensor maps and quantization. The
[execution contract](ARCHITECTURE.md) documents the assumptions behind those
proofs and the remaining trust boundary in LLVM and the runtime.

## Self-hosting

Stock Idris 2 on Chez builds the seed. The seed builds stage 1, then each
native compiler builds the next stage from the same sources and an empty
package directory.

[The bootstrap driver](tools/self.sh) compares stages 2 and 3 byte for byte
across executables, serialized requests, installed packages and TTC trees.
Stage 3 then builds and runs a client using `idris-json`, builds the native
`dev` tool and checks the runtime archive before atomically switching
`build/self/native.run`. The selector names the physical run directory. A failed build leaves the previous compiler in place.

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
| Apple Metal | `idris-llvm-device` (`./dev devices`, `libs/idris-array-device`) | `metal-apple10`, `metal-apple11` and temporary `metal-m2-max`. Cooperative tensors require Apple10 or Apple11. Each profile needs its own physical execution evidence. |
| NVIDIA PTX | `idris-llvm-device` (`./dev devices`, `libs/idris-array-device`) | `nvidia-ampere-86` (`sm_86`), `nvidia-blackwell-100` (`sm_100a`) and `nvidia-blackwell-103` (`sm_103a`). `./dev gpu-check` requires `ptxas`. Device execution remains a separate gate. |

The [resident projection workload](workloads/resident_projection/README.md)
runs typed array operations on CPU or Metal and emits PTX. The
[async PostgreSQL workload](workloads/async-postgres/README.md) drives Rust
futures over a live Unix socket.

## Libraries & packages

**Libraries (`libs/`):**

- [idris-linear](libs/idris-linear/) — linear lists, naturals, notation and string iterators.
- [idris-array](libs/idris-array/) — shape-indexed arrays, `Array.ML` views/sessions, linear arrays/vectors/bytes/parsers and rank-2 `Linear.ST`.
- [idris-array-device](libs/idris-array-device/) — typed array views lowered to verified CPU, Metal and PTX kernels.
- [idris-concurrency](libs/idris-concurrency/) — scoped tasks, linear permits, ordered `firstResult`, logical shards and capability-checked physical homes.
- [idris-hash](libs/idris-hash/) — KT128 hashing and linear Robin Hood hash tables.
- [idris-json](libs/idris-json/) — total JSON values, bounded lexer, parser and renderer (BSD-3-Clause, derived from Idris 2).
- [idris-test](libs/idris-test/) — dependently-typed search, swarm, stateful and interleaving property testing.

**Packages (`packages/`):**

- [rust2idris](packages/rust2idris/) — typed Rust-to-Idris binding generator and verified LLVM bitcode packager.
- [idris2ts](packages/idris2ts/) — TypeScript 7.1 content mapper and scoped Effect 4 host for Wasm64 libraries.
- [device-hosts](packages/device-hosts/) — native Metal runner (`Ml/`).

### Native Rust imports

[Rust2Idris](packages/rust2idris/README.md) generates Idris bindings and
LLVM bitcode from locked Cargo projects. The compiler verifies that the
bindings and linked archive agree on calling convention, frame bounds and
ownership. Its README builds the generator and runs the
[timer client](packages/rust2idris/examples/wake/Main.idr).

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

The [benchmark suite](bench/README.md) compares Idris programs with C and Rust
ones. Run `./dev self` before benchmarking `idris-llvm` or `c`.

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
