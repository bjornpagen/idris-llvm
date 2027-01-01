<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Async PostgreSQL workload

An Idris client owns one portal on one connection. Its Rust provider implements a single [extended-query exchange](https://www.postgresql.org/docs/current/protocol-flow.html#PROTOCOL-FLOW-EXT-QUERY) with [binary PostgreSQL messages](https://www.postgresql.org/docs/current/protocol-message-formats.html). The fixed statement binds an int8 row count and a float8 delay. The client checks the RowDescription before accepting one int8 per row.

The session starts a read-only transaction. Each Idris pull grants exactly one Execute credit, returned on completion, error or drop. No reads run between pulls. The client checks all 128 row positions, observes COMMIT and the idle ReadyForQuery status, and exercises a deadline, cancellation during a pending read, early close and a missing socket. `live` counts owned sessions and outstanding Execute credits. Every case requires zero remaining. The deadline race polls the row first. A lost connection or cancelled transaction is closed locally and never pooled. Local cleanup does not establish a server-side rollback.

Use a **private disposable** server with Unix sockets in a directory accessible only to its owner. This probe sends no password, negotiates no TLS and accepts only PostgreSQL AuthenticationOk. It always uses the dedicated `idr` role and the `postgres` database.

## Check the native client

Start at the repository root after `./dev bootstrap` and `./dev self`, with
`rustup` on `PATH`. As in the [Rust2Idris examples](../../packages/rust2idris/README.md#build-test-and-run-the-native-examples),
the native compiler, package prefix and runtime come from one published run.
Cargo fetches the locked dependencies and Rust's core library dependencies
into a temporary directory. All subsequent steps run offline.

Leave `PG_SOCKET` unset to build the driver, verify the generated imports
and compile the checked client without a server. To exercise the transaction
and cancellation paths, export `PG_SOCKET` with the full path to the private
server's socket file before running the block.

```sh
(
  set -eu
  root=$(pwd -P)
  . "$root/tools/toolchain.sh"
  use_native_compiler
  RUSTC=$(project_rustc)
  export RUSTC RUSTUP_HOME="$toolchain/rustup" LLVM_BIN="$llvm_bin"
  work=$(mktemp -d "${TMPDIR:-/tmp}/pg.XXXXXXXX")
  trap 'rm -rf "$work"' EXIT
  export CARGO_HOME="$work/cargo" CARGO_TARGET_DIR="$work/target"
  export PATH="$CARGO_TARGET_DIR/debug:${RUSTC%/*}:$LLVM_BIN:$PATH"
  pg="$root/workloads/async-postgres"
  cd "$work"
  export CARGO_NET_OFFLINE=false
  cargo fetch --locked --target host-tuple --manifest-path "$rust_project/Cargo.toml"
  cargo fetch --locked --target host-tuple -Zbuild-std=core --manifest-path "$pg/Cargo.toml"
  export CARGO_NET_OFFLINE=true
  cargo build --locked --manifest-path "$rust_project/Cargo.toml" --bin rust2idris
  cargo build --locked --release --manifest-path "$pg/Cargo.toml" -p pg_stream
  rust2idris generate --host native --manifest "$pg/RustImports.toml" --out "$work/portal"
  rust2idris verify --out "$work/portal"
  "$idris_llvm" --prefix "$checkout_prefix" --tool-processes=1 --rust-package "$work/portal" \
    --total --checked "$pg/Main.idr" -o "$work/client"
  if [ -n "${PG_SOCKET:-}" ]; then "$work/client" "$PG_SOCKET"; fi
)
```

Regenerate the package and rebuild the client together after changing
[Cargo.lock](Cargo.lock). Its digest is part of the import contract.

## Provider boundaries

The driver uses `thiserror` with default features disabled. It keeps operation-specific errors private and converts them to integer codes at the Idris boundary.

The [tokio-postgres dependency graph](https://github.com/rust-postgres/rust-postgres/blob/master/tokio-postgres/Cargo.toml) retains Tokio I/O and codec dependencies even when its optional network and timer features are disabled. This freestanding workload uses the shared reactor directly. It does not embed that driver or start an executor. Only the fixed statement and protocol above are supported. Error codes are positive OS errors, -1 for an unexpected message, -2 for EOF, -3 for a server error and -4 for the client deadline. There is no general connection pool, concurrent block decoding or arbitrary SQL surface here.
