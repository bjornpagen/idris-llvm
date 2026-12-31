<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Rust2Idris

Generate typed Idris 2 imports from a locked Cargo crate. Pinned `rustc`
resolves each selected path and supplies its types, lifetimes, and ABI; a single
sealed contract drives Rust wrapper generation, Idris bindings, and ABI checks
(Chez `cdylib` or LLVM bitcode via `--rust-package`).

## Build

From `packages/rust2idris` (after `./dev bootstrap` with populated Cargo cache):

```sh
root=$(cd ../.. && pwd)
. "$root/tools/toolchain.sh"
export RUSTUP_HOME="$toolchain/rustup" CARGO_HOME="$toolchain/cargo"
export RUSTC="$(project_rustc)" LLVM_BIN="$toolchain/llvm/bin"
export PATH="${RUSTC%/*}:$LLVM_BIN:$toolchain/chez/bin:$PATH"
export CARGO_NET_OFFLINE=true
project="$PWD" work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/cargo"
cargo build --locked --offline
export PATH="$CARGO_TARGET_DIR/debug:$PATH"
stock="$toolchain/idris2/bin/idris2"
```

## `RustImports.toml`

Placed beside `Cargo.toml` and `Cargo.lock` with `version = 1`, `module`,
optional `package`, and `[[import]]` entries:

| Key | Meaning |
| --- | --- |
| `path`, `as` | public Rust path and Idris name |
| `args`, `self` | generic arguments and trait `Self` type |
| `result = "index-of:#2"` | returned index lies inside slice param |
| `result = "prefix-of:#1:#2"` | returned slice is prefix of `#1` of length `#2` |
| `result = "owned-copy:#1"` | copy `&mut [u8]` param and return owned buffer |
| `result = "handle:Name"` | constructor of an opaque Rust owner |
| `handle = "Name"` | method borrowing that owner |
| `driver = "owner"` | async function polled by the program's reactor |

`driver = "owner"` attests that construction, polling, and drop never block or
reenter dispatch. `--host` defaults to `both`; `inspect` prints the contract
without generating; `verify` checks published artifacts and runtime profile.

## Examples (`wake` and `search`)

```sh
hosted=$(selected_run "$root/build/hosted" current)
export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_HOSTED="$hosted" IDRIS_LLVM_RUNTIME_DIR="$hosted/runtime"
rust2idris generate --host both --manifest "$project/examples/wake/project/RustImports.toml" --out "$work/wake"
rust2idris verify --out "$work/wake"
mkdir "$work/client" && cp "$project/examples/wake/Main.idr" "$work/client/" && cd "$work/client"
sh "$work/wake/upstream/with-package.sh" "$stock" --cg chez --total -Werror -p rust-timers -o wake-host Main.idr
sh "$work/wake/upstream/with-package.sh" build/exec/wake-host
"$hosted/exec/idris-llvm" --prefix "$hosted/prefix" --tool-processes=1 --rust-package "$work/wake" --total --checked Main.idr -o wake && ./wake
```

* `examples/wake/Main.idr` (`rust-timers`) and `examples/wake/countdown/Main.idr`
  (`Countdown.toml`, `rust-countdown`) run on both hosts.
* `examples/search/Main.idr` (`rust-search`) and `examples/search/finder/Main.idr`
  (`Finder.toml`, `rust-finder`) use `--host chez` (synchronous handles and owned
  results are Chez-only).
* Native and owner imports require `#![no_std]`, matching `IDRIS_LLVM_RUNTIME_DIR`,
  and bounded acyclic machine frames. Cross-compilation and non-reactor async
  executors are not supported.
