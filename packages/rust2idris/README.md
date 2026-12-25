<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Rust2Idris

Generate typed Idris imports from a locked Cargo project. The pinned rustc
resolves each selected path and supplies its types, lifetimes and ABI. The
generator emits the Rust adapters and the Idris module from that one contract
and checks the compiled adapters against it. Stock Idris 2 on Chez loads the
result as a shared library. The compiler links it as LLVM bitcode through
`--rust-package`.

## Build the importer

Use the toolchain from `./dev bootstrap` and a populated offline Cargo cache.
Start in `packages/rust2idris`.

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

## Select imports

A selection file sits beside the project's `Cargo.toml` and `Cargo.lock`. It
gives `version = 1`, the Idris `module`, an optional `package` name and one
`[[import]]` per function.

| Key | Meaning |
| --- | --- |
| `path`, `as` | public Rust path and its Idris name |
| `args`, `self` | concrete generic arguments and the type implementing a trait method |
| `result = "index-of:#2"` | the returned index lies inside that slice parameter |
| `result = "prefix-of:#1:#2"` | the returned slice is a prefix of the first parameter with the second as its length |
| `result = "owned-copy:#1"` | copy a `&mut [u8]` parameter and return the copy |
| `result = "handle:Name"` | constructor of an opaque Rust owner |
| `handle = "Name"` | method borrowing that owner |
| `driver = "owner"` | async function polled by the program's reactor |

Parameters are named or counted from `#1`. `driver = "owner"` is the author's
promise that construction, polling and cleanup never block, never reenter
dispatch and end every outstanding access on drop. Rust cannot check that.

An owner's method returns unit, `Bool`, an integer up to 64 bits, a float or a
`Result<T, i32>` of these. A stream method returns `Option<T>`. A constructor
returns the owner or `Result<Self, i32>`. `--host` is `both` unless given, and
`inspect` prints the contract without generating. `verify` a native package with
the runtime profile it was generated with.

## Poll, wait and cancel on both hosts

The [timer client](examples/wake/Main.idr) polls a future that wakes itself,
awaits a timer and cancels another. After `./dev build` in the repository
root, run the following from the same shell.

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
"$hosted/exec/idris-llvm" --prefix "$hosted/prefix" --tool-processes=1 \
  --rust-package "$work/wake" --total --checked Main.idr -o wake
./wake
cd "$project"
```

Both print `pending`, `-7`, `42` and `cancelled`. The
[countdown client](examples/wake/countdown/Main.idr) pulls items from an owned
stream, closes one early and cancels a pending method. Use the same commands
with `Countdown.toml` and `-p rust-countdown`. Both hosts print `(55, 21)`.

The first poll calls the Rust function once. Byte and string arguments are
copied at admission, so the caller may change its buffer while the operation
is pending. A committed result wins over a later cancellation. An `Outcome`
separates `Completed` (application errors included), `Cancelled`,
`NotAdmitted` and `DriverError`. A crash can skip cleanup.

An owned stream is consumed by each pull and handed back with the item.
Cancelling a pending pull destroys it. The
[PostgreSQL workload](../../workloads/async-postgres/README.md) uses this
interface over a live socket.

## Slices and handles on Chez

The [search client](examples/search/Main.idr) prints the position of a file's
first zero byte. An index comes back as `Fin n` and a prefix as a view of the
original buffer, both checked at the boundary. The
[Finder client](examples/search/finder/Main.idr) keeps one Rust object across
two searches as a linear handle. Build them with `--host chez` and the
`with-package.sh` commands above, from `RustImports.toml` with
`-p rust-search` and from `Finder.toml` with `-p rust-finder`. Synchronous
handles and owned results (`String`, `Vec<u8>`, an owned copy) work on the
Chez host only.

## Packages

Regenerate a package after changing its sources, its lockfile or the importer.
Generation replaces the output directory, so use a dedicated one. `verify`
checks the published files against the receipt. Exported symbols carry the
contract digest, so packages from different contracts cannot be mixed.

Native and owner imports need a freestanding (`no_std`) dependency graph and
`IDRIS_LLVM_RUNTIME_DIR`, because the contract fixes the runtime's CPU,
features and page size. The importer measures every machine frame and refuses
recursion, indirect calls and reentry, so the compiler can bound the stack.
The compiler assumes every Rust call may have any effect.

## Limits

* Pinned nightly Rust only, exercised on arm64 macOS. Cross compilation and
  full workspace feature unification are not supported.
* No borrowed results other than a checked prefix, no mutable loans across a
  suspension, no executors other than the reactor, no async on Wasm.
