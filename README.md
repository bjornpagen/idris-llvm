<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

A whole-program compiler for a strict subset of Idris 2. Express a constraint
in a type, check it at compile time and erase the proof before code generation.

The checker, optimizer and code generators are written in Idris 2. The compiler
emits LLVM IR for native programs and freestanding WebAssembly libraries, and
Metal and PTX for explicitly scheduled kernels. Native programs use a Rust
runtime with reference counting and storage reuse. They need neither Chez
Scheme nor a tracing garbage collector.

**Development status** · The checker, optimizer and build system are changing
together on `main`. A checkout can fail to build. The commands below describe
the build and its checks. A successful hosted build alone does not establish
that the compiler can rebuild itself.

## One length, two vectors

Save this as `Main.idr` in the checkout root.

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

The program prints `42`. Both vectors have the same length `n`, so the two
clauses cover every possible pair of inputs. Change `[6, 10]` to `[6]` and
the call fails during type checking. There is no length comparison to write
and no mismatched-length branch to handle.

## Build and run

Start from the repository root on Apple Silicon macOS or a supported 64-bit
Linux host. Initialize the pinned sources and inspect the host first.

```sh
git submodule update --init
./dev doctor
```

Read the report even if the command exits successfully. For bootstrap, install
Git, Make, a C/C++ toolchain, Python 3, `m4`, `curl`, `tar`, `unzip`, `ccache`
and `rustup`. macOS needs Xcode Command Line Tools and GNU coreutils. Linux
needs glibc development files, kernel headers, `flock` and GNU `time`. The
Wasm64 tests also need Node.js with Memory64 support.

```sh
./dev bootstrap
./dev build
```

[Bootstrap](tools/bootstrap.sh) builds the [pinned toolchain](toolchain.lock.json)
under `.toolchain/`, including LLVM 24, Chez and stock Idris 2. The second
command builds the Chez-hosted compiler, runtime and packages. To try the
example immediately, use all three from the same build.

```sh
root=$(pwd -P)
host="$root/build/hosted/$(cat "$root/build/hosted/current.run")"
PATH="$root/.toolchain/chez/bin:$PATH" \
  IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_RUNTIME_DIR="$host/runtime" \
  "$host/exec/idris-llvm" --prefix "$host/prefix" --tool-processes=1 Main.idr -o dot
./dot
```

### Build the compiler with itself

```sh
./dev self
tools/compile.sh --tool-processes=1 Main.idr dot
./build/exec/dot
```

The [self-host driver](tools/self.sh) starts from the hosted compiler. Each
stage uses the previous compiler to rebuild packages in a fresh directory and
compile the next executable. Stages 2 and 3 must agree byte for byte on the
compiler, serialized request, compiler build tree and installed packages.
Stage 3 must then build and run a client before the driver publishes it.

[The compile wrapper](tools/compile.sh) uses that published native compiler.
`--tool-processes=N` sets the external tool budget. Add `-p PACKAGE` for an
installed package or `--checked` for runtime memory and ownership checks.

## What happens to a program

1. The [checker](compiler/checker/src/Core/) elaborates the source, checks
   how often values may be used and checks totality where required.
2. The [frontend](compiler/front/src/Front/Lower/) erases irrelevant arguments,
   specializes calls and lowers terms into **UOp**, a small intermediate
   language of typed regions, ordered statements and explicit exits.
3. The [verifier](compiler/uop/kernel/UOp/Arena.idr) checks the graph. The
   [optimizer](compiler/uop/pipeline/UOp/Pass/Pipeline.idr) transforms it and plans
   borrows, releases, storage reuse and stack frames.
4. The [emitters](compiler/uop/emit/UOp/Emit/) produce code for the selected
   target. The [native runtime](runtime/rust/) supplies counted storage, strings,
   big integers, I/O and an [explicit reactor](runtime/rust/reactor/).

Evaluation is eager. Consider a function that computes a discount by dividing
by the order size. Even if the caller discards the discount, a division by
zero must still fail. The [execution contract](ARCHITECTURE.md) follows this
distinction through optimization and explains what the compiler can prove.

The frontend needs a finite set of runtime types and function alternatives.
Open-ended polymorphism, cyclic ownership and in-place updates without
sufficient ownership evidence can produce an `unsupported` diagnostic.
[Quantity-zero arguments](compiler/checker/src/Core/LinearCheck.idr) can
disappear at runtime. A discarded runtime result alone never licenses erasure.

## Targets

| Output | Scope |
| --- | --- |
| Native executable | ARM64 macOS, ARM64 Linux and x86-64 Linux. LLVM generates code for the selected [CPU and page profile](compiler/uop/kernel/UOp/Target.idr). |
| Wasm64 library | Freestanding Memory64 with SIMD, bulk memory, tail calls and zero imports. See the [host interface](packages/idris2ts/README.md). |
| Apple Metal | Distinct M2 Max, Apple10 and Apple11 profiles. Cooperative tensors require the newer families. |
| NVIDIA PTX | Ampere `sm_86` and Blackwell `sm_100a` and `sm_103a`. |

Device work is explicit. Kernel generation, assembly and execution on a
physical device are separate checks. See the [device library](libs/idris-array-device/),
[Metal host](packages/device-hosts/Ml/) and [resident projection workload](workloads/resident_projection/).

## Check a change

| Command | What it exercises |
| --- | --- |
| `./dev --help` | Commands accepted by the [development driver](tools/idris/Main.idr) |
| `./dev uop-check` | UOp contracts and proof checks |
| `./dev test --filter hello` | One [small program](tests/hello/) with the checked runtime |
| `./dev test` | Full contract suite with checked and release runtimes |
| `./dev wasm-test` | Wasm64 library contracts in Node.js |
| `./dev devices` | Device packages and their dependencies |
| `./dev self` | Native bootstrap, stage parity and client checks |

The [Bazel targets](BUILD.bazel) are under development. Use the driver above
for the documented workflow.

## Explore the tree

- [Linear types](libs/idris-linear/), [arrays](libs/idris-array/) and
  [concurrency](libs/idris-concurrency/) supply the compiler's own data structures.
- [U-Net](libs/idris-ml/), its [CPU reference](libs/idris-ml-cpu/) and
  [Metal implementation](libs/idris-ml-metal/) show how a model uses those libraries.
- [Rust2Idris](packages/rust2idris/README.md) generates typed Rust bindings.
  The [PostgreSQL example](workloads/async-postgres/) uses asynchronous I/O.
- [Benchmarks](bench/README.md) compare programs written in Idris, C and Rust.

## License

[0BSD](LICENSE). The [checker](compiler/checker/LICENSE),
[JSON library](libs/idris-json/LICENSE) and [hole reporting](compiler/front/src/Front/Holes.idr)
include code derived from Idris 2 under BSD-3-Clause. See [NOTICE](NOTICE)
and [third-party licenses](LICENSES/).
