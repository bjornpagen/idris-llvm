<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-llvm

`idris-llvm` compiles a subset of Idris 2 to native executables and
freestanding Wasm64 libraries. The compiler is written in Idris 2 and can
compile itself. Native programs use a reference-counted Rust runtime.
They need neither a tracing garbage collector nor a Scheme installation.

The compiler specializes polymorphic code when it can determine a finite set
of runtime representations. It rejects programs outside that subset, including
reference cycles and unverified promises of in-place mutation. A program
accepted by stock Idris 2 can therefore receive an `unsupported` diagnostic
here. The diagnostic explains what failed, where, why, and how to proceed.

## Build the native compiler

Use an arm64 Mac or a 64-bit Linux host with glibc on arm64 or x86-64.
Start in the repository root.

```sh
git submodule update --init
./dev doctor
```

Read the report for missing tools. Bootstrap uses Git, Make, a C and C++
toolchain, Python 3, m4, tar, unzip, curl, ccache, GNU coreutils and rustup.
On macOS install the Xcode Command Line Tools. On Linux install the glibc
development files, kernel headers, `flock` and GNU `time`.

```sh
./dev bootstrap
./dev self
```

[Bootstrap](tools/bootstrap.sh) builds the [pinned toolchain](toolchain.lock.json)
under `.toolchain/`. Stock Idris 2 on Chez Scheme supplies the bootstrap
compiler. [Self-hosting](tools/self.sh) then builds three native stages, each
with a fresh package prefix. Stages 2 and 3 must agree byte for byte on the
compiler, serialized build request, installed packages and compiled module
files. The driver also builds and runs fresh clients before publishing stage 3.

Run `./dev self` again after changing the compiler, runtime or development
driver. `./dev build` builds the hosted compiler for bootstrap. Only a
successful self-host publishes a native compiler for the commands below.

## Compile a program

Save this as `Main.idr` in the repository root.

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

```sh
tools/compile.sh --tool-processes=1 Main.idr dot
./build/exec/dot
```

The program prints `42`. Both vectors have length `n`, so the two clauses
cover every possible pair. Replace `[6, 10]` with `[6]` and the type checker
rejects the call before code generation.

[The wrapper](tools/compile.sh) writes the executable under `build/exec/`
beside the source file. Use `--checked` for runtime ownership checks,
`-p PACKAGE` for an installed package or `--rust-package DIR` for a prepared
[Rust binding](packages/rust2idris/README.md). `--tool-processes=N` limits
concurrent external tools. `--cgu=N` fixes the number of code-generation
units independently of the number of workers. The compiler defaults to
one unit and the self-host recipe fixes 16 for reproducibility.

For faster development builds, pass `--no-lto`. This keeps UOp optimization
and compiles each unit separately, with stack checks before linking. Release builds use
ThinLTO by default so LLVM can optimize across units and import runtime
fast paths.

On arm64 macOS, [record and analyze a native Tracy capture](tools/tracy/README.md)
with `--tracy`. The compiler inserts profiling hooks automatically. A normal
build has no Tracy dependency.

## How compilation works

1. The [checker](compiler/checker/) elaborates the program and checks usage,
   coverage and totality. It [freezes checked declarations](compiler/checker/src/Idris/Snapshot.idr)
   into a dense vector indexed by declaration ID. When the checker still
   has the same encoded definition, both readers share the decoded data.
   The [frontend](compiler/front/src/Front/Lower/)
   erases quantity-zero arguments and specializes calls. A value used at
   runtime, such as an explicit length argument, can survive even when it
   also occurs in a type.
2. The [UOp IR](compiler/uop/kernel/UOp/Op.idr) has 38 instruction families.
   Each region has typed arguments, ordered statements and one exit. The
   [verifier](compiler/uop/kernel/UOp/Arena.idr) checks types, scope, dominance
   and linkage. The [pass pipeline](compiler/uop/pipeline/UOp/Pass/Pipeline.idr)
   carries forward the checks for unchanged bodies and rechecks replacements.
3. The optimizer preserves eager evaluation. For example, discarding a result
   cannot suppress division by zero. Borrow inference and
   [Perceus](compiler/uop/pipeline/UOp/Pass/Perceus.idr) place retains and
   releases. [Reuse analysis](compiler/uop/pipeline/UOp/Pass/ExpandReuse.idr)
   can then rebuild a value in a uniquely owned cell.
4. The [LLVM emitter](compiler/uop/emit/UOp/Emit/LLVM/) lowers the graph to
   LLVM IR. Native builds use LLVM 24 and [mold](tools/mold/main.rs).
   The Rust process supervisor runs Clang, which selects the pinned
   `idris-mold` worker. That worker calls the Rust mold library with
   statically linked LLVM. Its process owns the linker state and worker
   pool. Wasm64 uses LLVM’s `wasm-ld` (the Wasm driver of LLD). The
   [runtime](runtime/rust/) supplies arbitrary-precision arithmetic, strings,
   I/O and storage for recursive calls that outgrow their native frame budget.

[The execution contract](ARCHITECTURE.md) describes which properties are
proved in Idris, which are checked per program and which depend on LLVM,
the runtime or the host.

## Targets

| Output | Supported profiles and entry points |
| --- | --- |
| Native | arm64 macOS with 16 KiB pages, arm64 Linux with 4 or 16 KiB pages, and x86-64 Linux with 4 KiB pages and AVX2, FMA and BMI2. Programs link the runtime statically and use the system C library dynamically. |
| Wasm64 library | `wasm64-unknown-unknown` with Memory64, SIMD128, bulk memory, tail calls and zero imports. [idris2ts](packages/idris2ts/README.md) provides a TypeScript and Effect host. |
| Device kernels | The [device package](compiler/uop/device/) emits Apple Metal for M2 and Apple families 10 and 11, and NVIDIA PTX for `sm_86`, `sm_100a` and `sm_103a`. Generating kernel source, assembling it and executing it on hardware are separate checks. |

## Verify a change

After `./dev self`, run a small checked test with `./dev test --filter hello`.
For the full suite, use a Node.js version that can run TypeScript files and supports
Wasm Memory64. Install the TypeScript dependencies and export `CHROMIUM` with the full
path to a headless-capable browser executable.

```sh
(cd packages/idris2ts && pnpm install --frozen-lockfile)
./dev uop-check
./dev check-archive
./dev verify-prefix
./dev wasm-test
./dev test
```

The checks cover UOp contracts and proofs, runtime archive integrity,
installed packages, freestanding Wasm libraries, and the checked and release
runtimes. The test driver returns a nonzero status for unsupported tests.
Two tests require host facilities that macOS typically lacks.

- [strict-host](tests/strict-host/run) runs programs with a 512 MiB
  address-space limit set by `ulimit -v`.
- [memory-limit](tests/memory-limit/run) needs Linux cgroup v2 and a
  `systemd-run --user` scope with 64 MiB of memory and no swap.

Use `./dev --help` to list commands. See the [benchmark guide](bench/README.md)
for native comparisons, the [elaborator guide](bench/elaborator/README.md) for
type-checking workloads and [TODO.md](TODO.md) for outstanding work.

## License

Project code is [0BSD](LICENSE) except where marked. See [NOTICE](NOTICE),
[checker attribution](compiler/checker/LICENSE) and
[third-party licenses](LICENSES/THIRD-PARTY.md) for derived code,
dependencies and benchmark inputs.
