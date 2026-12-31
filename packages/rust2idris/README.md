<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Rust2Idris

Rust2Idris generates typed Idris imports from a locked Cargo project. The
pinned Rust compiler resolves each public path, including its types, lifetimes
and ABI. One contract drives both the Idris bindings and the Rust wrappers.

## Build, test and run the native examples

Start in the repository root after `./dev bootstrap` has populated the Cargo
cache and `./dev self` has published a native compiler. Run this block in a
POSIX shell with `rustup` on `PATH`. `use_native_compiler` selects stage 3,
its package prefix and its matching runtime from a single completed run.
The importer checks that the bootstrap tools are installed. Pass
`--host native` explicitly because the default is `both`.

```sh
(
  set -eu
  root=$(pwd -P)
  . "$root/tools/toolchain.sh"
  use_native_compiler
  RUSTC=$(project_rustc)
  export RUSTC RUSTUP_HOME="$toolchain/rustup" LLVM_BIN="$llvm_bin"
  export CARGO_HOME="$toolchain/cargo" CARGO_NET_OFFLINE=true
  work=$(mktemp -d "${TMPDIR:-/tmp}/rust2idris.XXXXXXXX")
  trap 'rm -rf "$work"' EXIT
  export CARGO_TARGET_DIR="$work/target"
  export PATH="$CARGO_TARGET_DIR/debug:${RUSTC%/*}:$LLVM_BIN:$PATH"

  cd "$rust_project"
  cargo build --locked --offline --bin rust2idris
  cargo test --workspace --locked --offline

  wake="$rust_project/examples/wake"
  cd "$work"
  run_wake_example() {
    rust2idris generate --host native --manifest "$wake/project/$1.toml" --out "$work/$1"
    rust2idris verify --out "$work/$1"
    "$idris_llvm" --prefix "$checkout_prefix" --tool-processes=1 --rust-package "$work/$1" \
      --total --checked "$wake/$2" -o "$work/$1-bin"
    "$work/$1-bin"
  }
  run_wake_example RustImports Main.idr
  run_wake_example Countdown countdown/Main.idr
)
```

The timer example prints `pending`, `-7`, `42` and `cancelled` on separate
lines. The countdown example prints `(55, 21)` after checking full consumption,
early close and cancellation. The temporary directory holds both generated
packages and executables until the block exits.

## Native imports

Place a manifest beside `Cargo.toml` and `Cargo.lock`. Set `version = 1`,
`module` and optionally `package`. Each `[[import]]` names a public Rust
`path` and its Idris name with `as`. See [RustImports.toml](examples/wake/project/RustImports.toml)
for timers and [Countdown.toml](examples/wake/project/Countdown.toml) for a
handle constructor and methods.

Use a freestanding `#![no_std]` dependency graph without a panic handler.
Native calls require fixed stack frames and an acyclic direct call graph.
Synchronous handles, owned results and cross-compilation are unsupported.
For async imports, `driver = "owner"` promises that construction, polling and
drop never block or reenter dispatch. The runtime reactor drives these tasks.
