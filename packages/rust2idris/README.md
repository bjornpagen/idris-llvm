# Rust2Idris

Generate typed Idris imports from a locked Cargo project. Native packages contain Idris source, a binary import descriptor and a single verified LLVM archive member. Both stock Idris 2 on Chez and native Idris can drive owner-polled Rust futures.

The pinned rustc resolves each public path in a downstream crate. It supplies parameter and result types, lifetime information and ABI. A common contract drives the Idris API and the Rust adapters. The generator checks the compiled wrappers against the transport before publishing them. The compiler accepts the package through `--rust-package` at both compilation and link time.

## Build the importer

Use the repository toolchain from `./dev bootstrap` and a populated offline Cargo cache. Start in `packages/rust2idris`.

```sh
root=$(cd ../.. && pwd)
. "$root/tools/toolchain.sh"
export RUSTUP_HOME="$toolchain/rustup" CARGO_HOME="$toolchain/cargo"
export RUSTC="$(project_rustc)" LLVM_BIN="$toolchain/llvm/bin"
export PATH="${RUSTC%/*}:$LLVM_BIN:$toolchain/chez/bin:$PATH"
export CARGO_NET_OFFLINE=true
project="$PWD"
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/cargo"
cargo build --locked --offline
export PATH="$CARGO_TARGET_DIR/debug:$PATH"
cli="$CARGO_TARGET_DIR/debug/rust2idris"
stock="$toolchain/idris2/bin/idris2"
```

## Poll, wait and cancel on both hosts

The [timer client](examples/wake/Main.idr) polls a future which wakes itself during its first poll, awaits a one-millisecond timer and cancels a long timer. After `./dev build` in the repository root, run the following from the same shell.

```sh
hosted=$(cd "$root/build/hosted/current" && pwd -P)
export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_HOSTED="$hosted" IDRIS_LLVM_RUNTIME_DIR="$hosted/runtime"
"$cli" generate --host both --manifest "$project/examples/wake/project/RustImports.toml" --out "$work/wake"
"$cli" verify --out "$work/wake"
mkdir "$work/client"
cp "$project/examples/wake/Main.idr" "$work/client/"
cd "$work/client"
sh "$work/wake/upstream/with-package.sh" "$stock" --cg chez --total -Werror -p rust-timers -o wake-host Main.idr
sh "$work/wake/upstream/with-package.sh" build/exec/wake-host
"$hosted/exec/idris-llvm" --prefix "$hosted/prefix" \
  --rust-package "$work/wake" --total --checked Main.idr -o wake
./wake
cd "$project"
```

The generator follows the locked Cargo graph to the reactor crate. When a dependency already selects the reactor, keep its manifest and Rust sources in sync with the generator checkout. A direct dependency may use a local Cargo alias.

The four output lines are `pending`, `-7`, `42` and `cancelled`. The [selection](examples/wake/project/RustImports.toml) specifies `driver = "owner"` per future. The selection is a promise by the adapter author that construction, polling and cleanup are nonblocking, use the program's driver, never reenter dispatch and end all outstanding access on drop. Rust's trait solver cannot establish those properties or eventual progress.

Rustc projects `Future::Output` on the selected concrete result. The generated outer future must be `'static`. The adapter takes scalars by value. It snapshots `&[u8]` and `&str` into the runtime heap during admission, so the caller can change a source buffer while the operation is pending. The provider borrows the snapshot from inside the pinned future. The first poll invokes the Rust function once, including any work it performs before returning a future. Driving another task on the owner can trigger that poll. Refusal or cancellation before the first poll skips the call. Dropping captured inputs or a transferred receiver can still run destructors. Local futures can be `!Send` and `!Unpin`.

Results include unit, booleans, integers up to 64 bits, floats and `Result<T, i32>` over those values. A collection call returns its status separately from the eight-byte payload at offset zero. A retained owner uses a second eight-byte slot for the next generation. An unsigned maximum cannot collide with a driver error. An owner result of type `usize` uses `Bits64`. Chez links the verified provider into one `libidris2_support` image with the reactor and heap. A blocking wait pins its result buffer for the duration of the collection-safe foreign call. The same reactor drives polling, notification and retirement on both hosts.

Use `delayValue` to wait directly. Use `withDelayValue` to run a linear continuation that consumes a scoped task and returns its matching receipt. `poll` returns either a replacement running task or a draining task. `requestCancel` enters draining and `join` collects the outcome after cleanup. A committed result wins a later cancellation. The final `Outcome` distinguishes `Completed` (including application errors), `Cancelled`, `NotAdmitted` and `DriverError`. These are normal-return guarantees. A process crash can interrupt cleanup.

## Pull an owned stream

The [countdown selection](examples/wake/project/Countdown.toml) names an inherent async constructor with `result = "handle:Cursor"`. It must return its concrete owner or `Result<Self, i32>`. Methods name the same family with `handle = "Cursor"` and borrow `&self` or `&mut self`. The generator checks the concrete receiver identity against the constructor.

The [countdown client](examples/wake/countdown/Main.idr) sums the complete stream, closes another early, and cancels a pending method. Use the timer commands above with `Countdown.toml`, this client, a separate output directory and `-p rust-countdown`. Both hosts print `(55, 21)`.

An idle value lives in a Rust slot. Each call consumes the previous generation and takes the value into a pinned future. Successful methods return a replacement generation beside their result. An async method returning `Option<T>` supplies one item per pull. `More` carries the only continuation, while `End` hands out a receipt to consume with `finish`. Cancelling the pending pull destroys the owner. Early close uses `closeCursor`. This protocol supports movable receivers that can be borrowed across suspension. It cannot keep a self-referential receiver at a permanently pinned address across calls.

The [PostgreSQL workload](../../workloads/async-postgres/README.md) runs this interface over a live Unix socket with one row of credit, typed errors, timer races and explicit retirement.

## Run the search client on Chez

The search client reads a file and prints the position of its first zero byte.

```sh
selection="$PWD/examples/search/project/RustImports.toml"
"$cli" inspect --host chez --manifest "$selection"
"$cli" generate --manifest "$selection" --out "$work/package" --host chez
"$cli" verify --out "$work/package"
cp examples/search/Main.idr "$work/"
cd "$work"
sh package/upstream/with-package.sh "$stock" --cg chez --total -Werror -p rust-search -o first-zero Main.idr
printf 'abc\000def\000' > payload
sh package/upstream/with-package.sh build/exec/first-zero payload
sh package/upstream/with-package.sh build/exec/first-zero payload 3
cd "$project"
"$cli" generate --manifest examples/search/project/Finder.toml --out "$work/finder" --host chez
"$cli" verify --out "$work/finder"
mkdir "$work/owner"
cp examples/search/finder/Main.idr "$work/owner/"
cd "$work/owner"
sh ../finder/upstream/with-package.sh "$stock" --cg chez --total -Werror -p rust-finder -o find-zero Main.idr
sh ../finder/upstream/with-package.sh build/exec/find-zero ../payload Main.idr
```

`with-package.sh` runs the command with the generated package and library directories on the search path. It works from outside the build directory. Keep the generated package intact. Only use a dedicated output directory, since regeneration replaces it. Each generation repeats selection. A dependency's source can change without changing a lockfile. The receipt covers the published files and can be checked without compiling again.

## What the example establishes

The selection names `memchr::memchr` and requests an index in its second argument. The generated core checks a Rust `for<'a> fn(u8, &'a [u8]) -> Option<usize>`. At the Idris boundary, `measure` packages the observed length with the buffer. `findByte` returns `IO (Either BoundaryError (Maybe (Fin n)))`. Absence and invalid results have different representations. `before` constructs a bounded view without copying the prefix. The bound describes an index in the measured buffer. It says nothing about subsequent writes through other aliases.

An optional byte count limits the search to a prefix. The second import, [`byte_windows::prefix`](examples/search/project/slices/src/lib.rs), returns `Option<&[u8]>`. The extractor checks which input supplies the lifetime. That alone cannot prove the slice starts at byte zero. The core checks the range for a nonempty prefix and returns only its length. An empty prefix retains the owner and exposes no bytes. The Idris result is `IO (Either BoundaryError (Maybe (Window n k)))`. An oversized request returns `Right Nothing` when the count fits the transport. The erased bound lets `windowBytes` expose a `SizedBuffer k` to `findByte` using the existing buffer. No Rust reference survives the call.

Both hosts pass a pointer to the first byte and a signed 64-bit byte count. An empty slice has length zero and the adapter reads no bytes. Synchronous search borrows the selected prefix directly, creates no task and uses no reactor.

## A scoped Rust owner on Chez

The [Finder client](examples/search/finder/Main.idr) uses one stateful Rust finder for two searches. Its [selection](examples/search/project/Finder.toml) names a constructor and two methods. Rustc checks `Send` and `Sync` independently on the concrete type. This finder contains a `Cell<usize>`. It is movable between threads but cannot be shared concurrently. Neither fact grants a scheduling permission to the generated package.

The constructor can fail before the body runs. Its callback therefore cannot capture another linear owner. On success the body receives one linear handle with a fresh abstract scope. Each shared method returns the same handle to its linear continuation. The generated method uses `io_bind` so its continuation is consumed once. `finishFinder` releases the Rust object and constructs a completion value tied to that scope. This is a synchronous protocol for normal returns. It does not guarantee cleanup after a crash or interrupted IO.

The importer pairs methods with constructors by the concrete Rust type identity, including generic parameters. Only one shared receiver is admitted. The Rust adapter requires a static owner and recovers the concrete type via `Any`. Constructors that borrow an existing handle, consuming methods and exclusive receivers remain unsupported. This client uses stock Chez. The native compiler still needs owner registration and release operations.

## What a native descriptor means

Contract version 11 and binary `R2I` revision 5 record the ABI from the rustc invocation that builds each adapter. Native and owner imports require a freestanding dependency graph. Rust LTO composes the selected code and core into a single module. A small scalar wrapper can inline into its Idris caller. A larger slice operation may retain a direct call. The runtime owns panic handling, allocation and CPU initialization. The import archive excludes Rust's bundled compiler-builtins.

`inspect` and `generate` default to `--host both`. For native providers and owner jobs, set `IDRIS_LLVM_RUNTIME_DIR` to the runtime from `./dev build`. Cargo resolves the consumer offline with its lockfile, then compiles the probe and providers for the same explicit target. The contract digest covers the runtime's Rust triple, CPU, feature changes and page size from `rust-target`. Verifying a package with native imports requires that same profile. Direct `--host chez` packages work without the native runtime.

Regenerate the provider and rebuild the client together when upgrading. The public `verifyLoadedContract` call reads the leading 64 bits. The linker uses the full contract identity. Every exported name includes the full contract digest, including destructors and result helpers. Each descriptor carries one local name from which the compiler derives the Idris declaration and linker symbol. The reactor's collection entry point returns a distinct cancelled outcome for poll, wait and cancel. A request to cancel can still lose to a completed result. An error while collecting a receipt is a separate driver failure.

A direct scalar carries its target-specific calling convention. For example, `ZeroExt8` requires `i8 zeroext` at an LLVM argument site. The compiler preserves the measured extension on both declarations and calls, including return values. Rust's debug text is diagnostic only.

The native generator requires fixed, non-unwinding C calls. A shared slice stays one operand until the host supplies its data address and checked extent. Each host uses the same scalar transport mapping. Concrete handle identities and their separate thread traits stay in the semantic contract. The selection file still uses syntax version 1. Regenerate packages made with earlier contracts.

The compiler reads `native/imports.r2i`. It binds the target, digest, archive basename and Idris module to the checked primitive names, symbols and scalar transports. Each wrapper carries a frame observation. The footer records reactor use and every private machine frame, including poll and drop callbacks. Frame sizes are measured after LLVM inserts prologues and epilogues. The importer checks the composed call graph for cycles, indirect calls and reentry, compares it with the machine functions and checks external symbols before and after lowering. The final driver accounts for the target and link-time observations. The JSON files are build evidence. The receipt detects changes to the published files and assumes a trusted generator and package directory.

## Scope of this cut

* This is a developer tool. Use the pinned nightly, rustc-dev, stock Idris 2 on Chez and the pinned LLVM tools. There is no stable Rust build.
* The exercised host is arm64 macOS. The Cargo consumer has direct dependencies, a local `Cargo.toml`, a `Cargo.lock` and an explicit selection. Full workspace feature unification and cross compilation remain work.
* Arbitrary borrowed outputs, suspended mutable buffer loans, providers requiring ambient executors, async Wasm and the incremental Chez backend are outside this interface. The compiler treats Rust imports conservatively for effects and aliasing.
