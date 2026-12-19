<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Patchflight Native Tokio Host Component (`patchflight/host-abi/v1`)

This package is a **separately verified native host component** for executor-dependent
libraries (`tokio`, `hyper`, `postgres-protocol`, `pijul-core`, and AWS SigV4 HTTP
transport) compiled into a single statically-linked `idris-llvm` executable via
`--host-package`.

Normal `--rust-package` imports continue to use `packages/rust2idris` and its strict
`hosts/native/src/frames.rs` verifier with **zero exemptions**. The `#![no_std]` core
runtime (`libidris_rt.a` / `libidris_rt_checked.a`) stays TLS-free, init-section-free,
`panic = "abort"`, and verified by `./dev check-archive`.

## Architectural Boundaries

- **Single Tokio runtime per process:** `hostInit` constructs one multi-threaded Tokio
  runtime (bounded blocking pool `<= 8` threads) and refuses duplicate initialization.
- **Allocator separation:** `libidris_tokio_host.a` uses `#[global_allocator] static HOST_ALLOCATOR: std::alloc::System = std::alloc::System;` and never allocates from or
  touches Idris's `snmalloc` heap.
- **Zero Rust callbacks into Idris & zero foreign heap borrows:** every input `Buffer`
  slice is copied synchronously into Rust-owned `Vec<u8>` during `hostAdmit`. Completions,
  credits, and SSE chunks are pushed into bounded per-shard queues and owner-pulled via
  `hostPoll`. Verified statically by `host-verify` (`llvm-nm --undefined-only` rejects any
  reference to `idris_rt_*`, `idris_sn_*`, or `__idris_*`).
- **Generation fencing & single retirement:** every live ticket is keyed by
  `(ticketId, generation)`. Terminal delivery or cancellation retires that pair once into
  the retired set; late completions and duplicate cancels are permanently refused.
- **T11 atomic exchange ceiling:** `OP_PG_PIPELINE_EXCHANGE` (`action = "pipeline"`)
  atomically increments the per-`requestId` counter BEFORE wire dispatch and fails with
  `RES_REFUSED_BUDGET_EXCEEDED` if the ceiling (`t11ExchangeCeiling`, default `1`) would
  be exceeded—even across concurrent parallel subtasks sharing one `requestId`.
- **Reserved cancellation capacity:** `reservedCancelCapacity = 64` allows cancellations
  to succeed even while normal admission is saturated at `maxInFlightRequests`.
- **Panic containment:** all 7 C-ABI entrypoints wrap execution in `panic::catch_unwind`
  and every spawned Tokio task runs inside `CatchUnwindFuture`, converting panics into
  bounded `RES_TRANSPORT_ERROR` completions without unwinding across the C ABI or aborting
  the single native executable.

## Closed 7-Symbol C-ABI Surface

Contract digest: `bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4`
(`prefix = 0xbbef2850f7058540`).

1. `r2i_<digest>_contractDigestPrefix() -> u64`
2. `r2i_<digest>_hostInit(abi_rev, required_caps, limits_ptr, limits_len) -> i64`
3. `r2i_<digest>_hostAdmit(handle, meta_ptr, meta_len, payload_ptr, payload_len, out_ticket_ptr, out_ticket_len) -> i64`
4. `r2i_<digest>_hostCancel(handle, ticket_id, generation) -> i64`
5. `r2i_<digest>_hostPoll(handle, owner_shard, wait_ms, out_hdr_ptr, out_hdr_len, out_body_ptr, out_body_len) -> i64`
6. `r2i_<digest>_hostStats(handle, out_stats_ptr, out_stats_len) -> i64`
7. `r2i_<digest>_hostShutdown(handle, drain_timeout_ms) -> i64`

## Typed Idris Modules Included in `dist/native/src/`

- `Patchflight.Host`: opaque `HostHandle`, `Ticket`, `RequestMeta`, `Completion`,
  `HostStats`, `verifyLoadedContract`, `hostInit`, `hostAdmit`, `hostCancel`,
  `hostPoll`, `hostStats`, `hostShutdown`.
- `Patchflight.Host.DbPlan`: pure `DbPlan` / `DbStmt`, linear `(1 cap : RequestCap)`,
  `warmupPgPool`, `runDbPlan` (T11 single-exchange ceiling enforced both by linear
  type and atomically inside the host before wire dispatch).
- `Patchflight.Host.SqsBatch`: `SqsSendEntry`, `SqsReceivedMessage`, `SqsDeleteEntry`,
  `SqsBatchConfig`, `sendSqsBatch`, `receiveSqsBatch`, `deleteSqsBatch` (`<= 10`
  entries per batch, per-entry `ok`/`retryable_failure`/`permanent_failure` reporting,
  `ReceiptHandleIsInvalid`, caller `deadlineMs` enforcement, zero durable watermark
  state in the host).

## Link Manifest & Dynamic Dependencies

Linking `packages/native-host/dist/native/libidris_tokio_host.a` alongside
`libidris_rt.a` or `libidris_rt_checked.a` with `-Wl,-dead_strip` (macOS) or
`-Wl,--gc-sections` (Linux) eliminates all unreferenced `git2`/`libgit2` archive
members from `pijul-core`:

- **Verified macOS ARM64 (`otool -L`, all 7 C-ABI entrypoints reachable):**
  `/usr/lib/libSystem.B.dylib` **only** (zero `libgit2`, zero extra frameworks,
  zero `__mod_init_func` constructors, `4.7 MiB` linked executable).
- **Important for RefC / non-`idris-llvm` linkers:** pass `-Wl,-dead_strip`
  (macOS) or `-Wl,--gc-sections` (Linux) when linking `libidris_tokio_host.a`;
  without dead-stripping, unreferenced `pijul-core` archive members may reference
  `libgit2`.

## Licensing & Dependency Note

`idris-tokio-host` links `pijul-core 1.0.0-beta.26` directly in-process (zero Pijul CLI
subprocesses). `pijul-core 1.0.0-beta.26` is licensed under **GPL-2.0-or-later** and
currently requires default features due to an upstream missing `#[cfg(feature = "git2")]`
gate at `pijul-core/src/pristine/mod.rs:1666-1667` (`idris-tokio-host` never calls any
`git2` API). Because `packages/native-host/` is an optional external `--host-package`,
`idris-llvm` itself remains `0BSD` and does not link `libidris_tokio_host.a`.

## Building and Verifying Offline

```bash
CARGO_TARGET_DIR=/path/to/scratch/native-host-target \
  packages/native-host/build-host.sh
```

This builds `packages/native-host/dist/native/libidris_tokio_host.a`, seals
`packages/native-host/dist/native/imports.r2i` (`R2I\x05`) and
`packages/native-host/dist/host-manifest.json`, and runs `packages/native-host/host-verify`.
