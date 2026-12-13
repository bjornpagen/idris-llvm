# Async PostgreSQL workload

An Idris client owns one portal on one connection. Its Rust provider implements a single [extended-query exchange](https://www.postgresql.org/docs/current/protocol-flow.html#PROTOCOL-FLOW-EXT-QUERY) with [binary PostgreSQL messages](https://www.postgresql.org/docs/current/protocol-message-formats.html). The fixed statement binds an int8 row count and a float8 delay. The client checks the RowDescription before accepting one int8 per row.

The session starts a read-only transaction. Each Idris pull grants exactly one Execute credit, returned on completion, error or drop. No reads run between pulls. The client checks all 128 row positions, observes COMMIT and the idle ReadyForQuery status, and exercises a deadline, cancellation during a pending read, early close and a missing socket. `live` counts owned sessions and outstanding Execute credits. Every case requires zero remaining. The deadline race polls the row first. A lost connection or cancelled transaction is closed locally and never pooled. Local cleanup does not establish a server-side rollback.

Use a **private disposable** server with Unix sockets in a directory accessible only to its owner. This probe sends no password, negotiates no TLS and accepts only PostgreSQL AuthenticationOk. It always uses the dedicated `idr` role and the `postgres` database.

## Run on both hosts

Build and publish the native compiler with `./dev self` from the checkout root. Follow the [importer setup](../../packages/rust2idris/README.md#build-the-importer) and have PostgreSQL server tools on PATH. In the same shell run the following commands.

```sh
set -eu
export IDRIS_LLVM_RUNTIME_DIR="$root/build/dev/runtime"
trap 'pg_ctl -D "$work/data" -m fast -w stop' EXIT
mkdir -m 700 "$work/socket"
initdb -D "$work/data" -U idr --auth-local=trust --auth-host=reject --no-locale --encoding=UTF8
pg_ctl -D "$work/data" -l "$work/server.log" -w start \
  -o "-c listen_addresses='' -k $work/socket -p 57693 -c unix_socket_permissions=0700"
socket="$work/socket/.s.PGSQL.57693"
pg="$root/workloads/async-postgres"
"$cli" generate --host both --manifest "$pg/RustImports.toml" --out "$work/portal"
"$cli" verify --out "$work/portal"
mkdir "$work/application"
cd "$work/application"
cp "$pg/Main.idr" .
sh "$work/portal/upstream/with-package.sh" "$stock" --cg chez --total -Werror -p rust-portal -o portal Main.idr
sh "$work/portal/upstream/with-package.sh" build/exec/portal "$socket"
"$root/tools/compile.sh" --rust-package "$work/portal" --checked Main.idr portal-native
build/exec/portal-native "$socket"
```

## Provider boundaries

The [tokio-postgres dependency graph](https://github.com/rust-postgres/rust-postgres/blob/master/tokio-postgres/Cargo.toml) retains Tokio I/O and codec dependencies even when its optional network and timer features are disabled. This freestanding workload uses the shared reactor directly. It does not embed that driver or start an executor. Only the fixed statement and protocol above are supported. Error codes are positive OS errors, -1 for an unexpected message, -2 for EOF, -3 for a server error and -4 for the client deadline. There is no general connection pool, concurrent block decoding or arbitrary SQL surface here.
