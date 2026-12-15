<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

A self-hosting, whole-program compiler for a strict subset of Idris 2.

The type checker, optimizer and code generators are written in Idris. The
native compiler builds itself through LLVM 24. Two successive builds must
produce byte-identical executables, compiler IR and package trees.

Native programs use reference counting, in-place reuse and a bounded native
stack. They run without a tracing garbage collector or a Scheme runtime.

[Quick start](#quick-start) · [Architecture](ARCHITECTURE.md) · [Targets](#targets) · [Rust imports](#native-rust-imports) · [Wasm64](#wasm64-libraries)

## Quick start

Install Xcode Command Line Tools on macOS, or C and C++ compilers, glibc
development files and kernel headers on Linux. The bootstrap also uses
Git, m4, tar, curl, GNU coreutils, ccache, rustup, Make, CMake, Ninja and
Python.

```sh
git submodule update --init
./dev doctor
./dev bootstrap
./dev self
```

`./dev bootstrap` installs the [pinned toolchain](toolchain.lock.json) in
`.toolchain/`. The first build includes LLVM, Clang, LLD and Idris 2.
`./dev self` builds and verifies the native compiler.

Save this as `Main.idr` in the checkout.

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

[tools/compile.sh](tools/compile.sh) uses the compiler, packages and runtime
from the same build. Pass `--checked` to enable runtime checks for memory
and ownership errors.

## Pipeline & architecture

| Stage | Implementation |
| --- | --- |
| [Type checker](compiler/checker/) | Idris 2 elaboration, linearity and totality checking. The parser uses linear arrays. |
| [Frontend](compiler/front/src/Front/Lower/) | Erases proofs, specializes polymorphic functions and lowers typed terms to UOp. |
| [Optimizer](compiler/uop/src/UOp/Pass/Pipeline.idr) | Converts closures to tagged data and direct calls, fuses array operations, infers borrows and plans storage reuse. |
| [Code generation](compiler/uop/src/UOp/Emit/) | Emits LLVM IR for native code and Wasm64, and device code including Metal and PTX. |
| [Runtime](runtime/rust/) | Provides counted cells, frame stacks, strings, arithmetic and I/O. Native programs can also use worker threads and the I/O reactor. |

[UOp](compiler/uop/src/UOp/Op.idr) has 38 instruction families. Each region
declares its arguments, orders its statements and ends with a control transfer.
The [verifier](compiler/uop/src/UOp/Arena.idr) checks types, scope and ownership
as the graph changes.

**Memory.** [Borrow inference](compiler/uop/src/UOp/Pass/Borrow.idr) lets a
callee read a value without taking another reference.
[Perceus](compiler/uop/src/UOp/Pass/Perceus.idr) inserts the remaining reference
count operations. When the last owner takes a constructor apart, the compiler
can reuse its storage for a compatible result. A shared value stays intact.

**Recursion.** Proper tail calls keep the native stack flat. Eligible
tail calls under constructors become loops that fill the result directly.
For non-tail recursion the compiler moves pending work onto a
[separate frame stack](compiler/uop/src/UOp/Pass/FrameTransform.idr).
That stack can grow with the input. The native stack bound comes from
LLVM's frame sizes and the remaining call graph.

**Parallelism.** The compiler can [split eligible maps and searches](compiler/uop/src/UOp/Pass/Ordered.idr)
across workers. A map preserves input order. A search reports the first
match in source order, even if a later worker finishes first. The compiler
itself uses this machinery to count instructions across functions.

## Language & compiler guarantees

Idris evaluation is eager. Discarding a result still has to preserve a
crash, divergence or observable effect in the computation that produced it.
The compiler keeps the Idris meanings of `partial`, `covering` and `total`.

The frontend needs a closed set of runtime types and function alternatives.
Programs that need open-ended polymorphism can be refused, as can cyclic
ownership and unproven in-place updates. An `unsupported` diagnostic gives
the location, reason and guidance.

The middle end uses `%default total`. Its [machine-checked proofs](compiler/uop/src/UOp/Proof/)
cover specific properties of memory operations, layouts, arithmetic and
device schedules. The [execution contract](ARCHITECTURE.md) describes the
assumptions behind those proofs and the remaining trust in LLVM and the runtime.

## Self-hosting

Stock Idris 2 on Chez builds the seed. The seed builds stage 1, then each
native compiler builds the next stage from the same sources and an empty
package directory.

[The bootstrap driver](tools/self.sh) compares stages 2 and 3 byte for
byte. Stage 3 then builds and runs a client using `idris-json`, builds
the native `dev` tool and checks the runtime archive. Only then does it
switch `build/self/native` to the new compiler. A failed build leaves the
previous compiler in place.

```sh
./dev build       # Build the Chez-hosted compiler and runtimes
./dev uop-check   # Run the UOp contract checks
./dev self        # Rebuild and publish the native compiler locally
```

## Targets

| Target | Output |
| --- | --- |
| Apple Silicon | ARM64 macOS executable, 16 KiB pages, `libSystem` |
| ARM64 Linux | Linux executable, 4 KiB or 16 KiB pages, glibc |
| x86-64 Linux | Linux executable, 4 KiB pages, AVX2, FMA and BMI2, glibc |
| [WebAssembly](#wasm64-libraries) | Freestanding Wasm64 library with Memory64, SIMD128 and tail calls |
| Apple Metal | Compute kernels including 8×8×8 SIMD-group matrix operations |
| NVIDIA PTX | Compute kernels including 16×8×16 tensor-core matrix operations on `sm_86` |

The [resident projection example](workloads/resident_projection/README.md)
runs an array operation on CPU or Metal and can emit PTX or StableHLO.

### Native Rust imports

[Rust2Idris](packages/rust2idris/README.md) generates Idris bindings and
LLVM bitcode from Rust signatures. The compiler checks that the bindings
and the linked code agree on the calling convention and ownership of inputs.

With `rust2idris` on `PATH`, run the [timer client](packages/rust2idris/examples/wake/Main.idr)
from the checkout root.

```sh
work=$(mktemp -d)
example=packages/rust2idris/examples/wake
rust2idris generate --host native --manifest "$example/project/RustImports.toml" --out "$work/timers"
tools/compile.sh --checked --rust-package "$work/timers" "$example/Main.idr" wake
"$example/build/exec/wake"
```

### Wasm64 libraries

Save this module as `Casting.idr` at the checkout root.

```idris
module Casting

public export
decimal : String -> Double
decimal text = cast text
```

```sh
sh -eu <<'SH'
root=$(pwd -P)
. tools/toolchain.sh
use_native_compiler
"$idris_llvm" --prefix "$checkout_prefix" --target wasm64-unknown-unknown \
  --source-dir "$PWD" --total --library Casting.idr -o build/Casting.idr.wasm
SH
```

Each instance handles one synchronous call at a time. The host copies the
result before `end` reclaims the call's memory. [idris2ts](packages/idris2ts/README.md)
provides a TypeScript host.

## Running benchmarks

The [benchmark suite](bench/README.md) contains 34 programs with Idris,
C and Rust implementations. The runner checks outputs and writes the
measurements to JSON and HTML under `build/`.

```sh
./dev bench --compilers idris-llvm,c --runs 3 fib tak qsort
```

## License

`idris-llvm` is released under [0BSD](LICENSE).

`compiler/checker/` is derived from Idris 2 and distributed under its
[BSD-3-Clause license](compiler/checker/LICENSE). Full license texts and
third-party component attribution are in [`NOTICE`](NOTICE) and [`LICENSES/`](LICENSES/).
