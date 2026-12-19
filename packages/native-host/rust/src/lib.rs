// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Separately verified Patchflight Tokio Host Component (`patchflight/host-abi/v1`).
//!
//! Architectural invariants enforced here:
//! - Allocator separation: uses `std::alloc::System` (never Idris's `snmalloc`).
//! - Single Tokio runtime instance per process; double-init is refused.
//! - Zero Rust callbacks into Idris: completions/credits/chunks are pushed to
//!   bounded per-shard queues and owner-pulled via `hostPoll`.
//! - Zero borrowed Idris heap pointers survive `hostAdmit`: input bytes are
//!   copied synchronously into Rust-owned `Vec<u8>` during admission.
//! - Generation fencing & single retirement: a retired generation can never
//!   deliver a late completion or be cancelled twice.
//! - T11 request-ID propagation & atomic exchange ceiling: concurrent tasks
//!   sharing a `requestId` increment the same `AtomicU64` BEFORE wire dispatch;
//!   exceeding `t11ExchangeCeiling` fails with `RESULT_REFUSED_BUDGET_EXCEEDED`.
//! - Reserved cancellation capacity (`reservedCancelCapacity = 64`) works even
//!   when normal admission is at `maxInFlightRequests`.
//! - Panic containment: every C-ABI entrypoint wraps work in `catch_unwind`
//!   and every spawned Tokio task runs inside `CatchUnwindFuture` (`panic =
//!   "unwind"` inside the separately verified host component) so Rust panics
//!   are turned into bounded `RES_TRANSPORT_ERROR` completions and never
//!   unwind across the C ABI into Idris or crash the process.

mod aws_ops;
mod http_ops;
mod pg_ops;
mod pijul_ops;

use aws_ops::{AwsOpPayload, LoopbackAwsMock, SharedAwsMock};
use http_ops::{HttpOpPayload, LoopbackHttpServer, SharedLoopbackHttp};
use parking_lot::{Condvar, Mutex};
use pg_ops::{PgError, PgPipelineRequest, PgWarmPool, SharedPgPool};
use pijul_ops::PijulOpPayload;
use std::collections::{HashMap, HashSet, VecDeque};
use std::future::Future;
use std::panic::{self, AssertUnwindSafe};
use std::pin::Pin;
use std::slice;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::task::{Context, Poll};
use std::time::Duration;
use tokio::runtime::{Builder as RtBuilder, Runtime};
use tokio::task::JoinHandle;

#[global_allocator]
static HOST_ALLOCATOR: std::alloc::System = std::alloc::System;

/// Leading 64 bits of SHA-256("patchflight/host-abi/v1:Patchflight.Host:contractDigestPrefix,hostInit,hostAdmit,hostCancel,hostPoll,hostStats,hostShutdown").
pub const CONTRACT_DIGEST_PREFIX: u64 = 0xbbef_2850_f705_8540;

pub const ABI_REVISION_V1: u64 = 1;
pub const CAP_HTTP_HYPER_V1: u64 = 1 << 0;
pub const CAP_PG_PIPELINE_V1: u64 = 1 << 1;
pub const CAP_PIJUL_NATIVE_V1: u64 = 1 << 2;
pub const CAP_AWS_SDK_V1: u64 = 1 << 3;
pub const CAP_CHECKER_RESIDENT_V1: u64 = 1 << 4;
pub const ALL_CAPS_V1: u64 = CAP_HTTP_HYPER_V1
    | CAP_PG_PIPELINE_V1
    | CAP_PIJUL_NATIVE_V1
    | CAP_AWS_SDK_V1
    | CAP_CHECKER_RESIDENT_V1;

// Operation tags matching `contracts/host-abi.v1.json`
pub const OP_HTTP_REQUEST_ACCEPT: u64 = 1;
pub const OP_HTTP_RESPONSE_SEND: u64 = 2;
pub const OP_HTTP_SSE_EMIT: u64 = 3;
pub const OP_PG_PIPELINE_EXCHANGE: u64 = 4;
pub const OP_PIJUL_BLOCKING_OP: u64 = 5;
pub const OP_AWS_SQS_OP: u64 = 6;
pub const OP_AWS_S3_OP: u64 = 7;
pub const OP_AWS_ECS_OP: u64 = 8;
pub const OP_CHECKER_SNAPSHOT_OP: u64 = 9;
pub const OP_CANCEL_TICKET: u64 = 10;

// Result tags matching `contracts/host-abi.v1.json`
pub const RES_NONE: i64 = 0;
pub const RES_OK: i64 = 1;
pub const RES_CREDIT: i64 = 2;
pub const RES_CHUNK: i64 = 3;
pub const RES_CANCELLED: i64 = 4;
pub const RES_REFUSED_OVERLOAD: i64 = 5;
pub const RES_REFUSED_BUDGET_EXCEEDED: i64 = 6;
pub const RES_REFUSED_INVALID_GENERATION: i64 = 7;
pub const RES_TRANSPORT_ERROR: i64 = 8;
pub const RES_COMMIT_UNKNOWN: i64 = 9;

// Hard upper limits from `contracts/host-abi.v1.json`
pub const DEFAULT_MAX_IN_FLIGHT: u64 = 1024;
pub const DEFAULT_MAX_BUFFERED_BYTES_PER_STREAM: u64 = 262_144;
pub const DEFAULT_MAX_BLOCKING_THREADS: u64 = 8;
pub const DEFAULT_MAX_PAYLOAD_BYTES: u64 = 16_777_216;
pub const DEFAULT_RESERVED_CANCEL_CAPACITY: u64 = 64;

#[derive(Debug, Clone, Copy)]
struct HostLimits {
    max_in_flight: u64,
    max_buffered_bytes_per_stream: u64,
    max_blocking_threads: u64,
    max_payload_bytes: u64,
    reserved_cancel_capacity: u64,
}

#[derive(Debug, Clone, Copy)]
struct RequestMeta {
    op_tag: u64,
    request_id: u64,
    owner_shard: u64,
    generation: u64,
    deadline_ms: u64,
    byte_budget: u64,
    t11_exchange_ceiling: u64,
}

#[derive(Debug)]
struct CompletionEvent {
    result_tag: i64,
    ticket_id: u64,
    generation: u64,
    request_id: u64,
    pg_exchanges_used: u64,
    detail_code: u64,
    terminal: bool,
    body: Vec<u8>,
}

struct ShardQueue {
    events: Mutex<VecDeque<CompletionEvent>>,
    ready: Condvar,
}

impl ShardQueue {
    fn new() -> Self {
        Self {
            events: Mutex::new(VecDeque::new()),
            ready: Condvar::new(),
        }
    }

    fn push(&self, ev: CompletionEvent) {
        self.events.lock().push_back(ev);
        self.ready.notify_one();
    }

    fn pop_wait(&self, wait_ms: u64) -> Option<CompletionEvent> {
        let mut guard = self.events.lock();
        if let Some(ev) = guard.pop_front() {
            return Some(ev);
        }
        if wait_ms == 0 {
            return None;
        }
        let _ = self.ready.wait_for(&mut guard, Duration::from_millis(wait_ms));
        guard.pop_front()
    }
}

/// Zero-dependency Future wrapper that catches Rust panics at every poll
/// boundary inside the Tokio host component so no task panic can crash the
/// host runtime or leak a live ticket.
struct CatchUnwindFuture<F>(F);

impl<F: Future + Unpin> Future for CatchUnwindFuture<F> {
    type Output = Result<F::Output, ()>;

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let this = &mut *self;
        match panic::catch_unwind(AssertUnwindSafe(|| Pin::new(&mut this.0).poll(cx))) {
            Ok(Poll::Pending) => Poll::Pending,
            Ok(Poll::Ready(val)) => Poll::Ready(Ok(val)),
            Err(_) => Poll::Ready(Err(())),
        }
    }
}

struct LiveTicket {
    owner_shard: u64,
    generation: u64,
    request_id: u64,
    op_tag: u64,
    is_external_write: bool,
    cancelled: bool,
    terminal_enqueued: bool,
    handle: Option<JoinHandle<()>>,
}

struct TicketTable {
    live: HashMap<u64, LiveTicket>,
    /// Generations already retired — a late completion or duplicate cancel for
    /// any `(ticket_id, generation)` in this set is permanently fenced out.
    retired: HashSet<(u64, u64)>,
    cancel_in_flight: u64,
}

impl TicketTable {
    fn new() -> Self {
        Self {
            live: HashMap::new(),
            retired: HashSet::new(),
            cancel_in_flight: 0,
        }
    }
}

struct HostStatsCounters {
    admitted: AtomicU64,
    in_flight: AtomicU64,
    completed: AtomicU64,
    cancelled: AtomicU64,
    retired: AtomicU64,
    refused_overload: AtomicU64,
    refused_budget: AtomicU64,
    refused_gen: AtomicU64,
    pg_wire_exchanges: AtomicU64,
    unknown_effects_journaled: AtomicU64,
}

impl HostStatsCounters {
    fn new() -> Self {
        Self {
            admitted: AtomicU64::new(0),
            in_flight: AtomicU64::new(0),
            completed: AtomicU64::new(0),
            cancelled: AtomicU64::new(0),
            retired: AtomicU64::new(0),
            refused_overload: AtomicU64::new(0),
            refused_budget: AtomicU64::new(0),
            refused_gen: AtomicU64::new(0),
            pg_wire_exchanges: AtomicU64::new(0),
            unknown_effects_journaled: AtomicU64::new(0),
        }
    }
}

struct HostCore {
    limits: HostLimits,
    shutting_down: AtomicBool,
    next_ticket: AtomicU64,
    tickets: Mutex<TicketTable>,
    shards: Mutex<HashMap<u64, Arc<ShardQueue>>>,
    /// T11 atomic per-request PostgreSQL exchange accounting across concurrent subtasks.
    t11_exchanges: Mutex<HashMap<u64, Arc<AtomicU64>>>,
    /// Durable in-memory journal of unknown external outcomes (write timeouts / shutdown).
    unknown_journal: Mutex<Vec<(u64, u64, u64, String)>>,
    stats: HostStatsCounters,
    pg_pool: SharedPgPool,
    http_mock: SharedLoopbackHttp,
    aws_mock: SharedAwsMock,
}

impl HostCore {
    fn shard_queue(&self, shard: u64) -> Arc<ShardQueue> {
        let mut guard = self.shards.lock();
        Arc::clone(guard.entry(shard).or_insert_with(|| Arc::new(ShardQueue::new())))
    }

    fn t11_counter(&self, request_id: u64) -> Arc<AtomicU64> {
        let mut guard = self.t11_exchanges.lock();
        Arc::clone(
            guard
                .entry(request_id)
                .or_insert_with(|| Arc::new(AtomicU64::new(0))),
        )
    }

    /// Push a completion event only if `(ticket_id, generation)` is still live
    /// and has not already enqueued a terminal event (generation fence!).
    fn deliver(&self, ev: CompletionEvent) -> bool {
        let owner_shard = {
            let mut tbl = self.tickets.lock();
            if tbl.retired.contains(&(ev.ticket_id, ev.generation)) {
                return false;
            }
            let Some(ticket) = tbl.live.get_mut(&ev.ticket_id) else {
                return false;
            };
            if ticket.generation != ev.generation {
                return false;
            }
            if ticket.terminal_enqueued {
                return false;
            }
            if ev.terminal {
                ticket.terminal_enqueued = true;
            }
            ticket.owner_shard
        };
        self.shard_queue(owner_shard).push(ev);
        true
    }
}

struct RuntimeHost {
    id: u64,
    rt: Runtime,
    core: Arc<HostCore>,
}

static ACTIVE_HOST: Mutex<Option<RuntimeHost>> = Mutex::new(None);
static NEXT_HOST_ID: AtomicU64 = AtomicU64::new(1);

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off + 8)?;
    Some(u64::from_le_bytes(slice.try_into().ok()?))
}

fn write_u64_le(dst: &mut [u8], off: usize, v: u64) {
    dst[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn parse_limits(buf: &[u8]) -> Option<HostLimits> {
    if buf.is_empty() {
        return Some(HostLimits {
            max_in_flight: DEFAULT_MAX_IN_FLIGHT,
            max_buffered_bytes_per_stream: DEFAULT_MAX_BUFFERED_BYTES_PER_STREAM,
            max_blocking_threads: DEFAULT_MAX_BLOCKING_THREADS,
            max_payload_bytes: DEFAULT_MAX_PAYLOAD_BYTES,
            reserved_cancel_capacity: DEFAULT_RESERVED_CANCEL_CAPACITY,
        });
    }
    if buf.len() < 40 {
        return None;
    }
    let max_in_flight = read_u64_le(buf, 0)?;
    let max_buffered_bytes_per_stream = read_u64_le(buf, 8)?;
    let max_blocking_threads = read_u64_le(buf, 16)?;
    let max_payload_bytes = read_u64_le(buf, 24)?;
    let reserved_cancel_capacity = read_u64_le(buf, 32)?;
    if max_in_flight == 0
        || max_in_flight > DEFAULT_MAX_IN_FLIGHT
        || max_buffered_bytes_per_stream == 0
        || max_buffered_bytes_per_stream > DEFAULT_MAX_BUFFERED_BYTES_PER_STREAM
        || max_blocking_threads == 0
        || max_blocking_threads > DEFAULT_MAX_BLOCKING_THREADS
        || max_payload_bytes == 0
        || max_payload_bytes > DEFAULT_MAX_PAYLOAD_BYTES
        || reserved_cancel_capacity == 0
        || reserved_cancel_capacity > DEFAULT_RESERVED_CANCEL_CAPACITY
    {
        return None;
    }
    Some(HostLimits {
        max_in_flight,
        max_buffered_bytes_per_stream,
        max_blocking_threads,
        max_payload_bytes,
        reserved_cancel_capacity,
    })
}

fn parse_meta(buf: &[u8]) -> Option<RequestMeta> {
    if buf.len() < 56 {
        return None;
    }
    Some(RequestMeta {
        op_tag: read_u64_le(buf, 0)?,
        request_id: read_u64_le(buf, 8)?,
        owner_shard: read_u64_le(buf, 16)?,
        generation: read_u64_le(buf, 24)?,
        deadline_ms: read_u64_le(buf, 32)?,
        byte_budget: read_u64_le(buf, 40)?,
        t11_exchange_ceiling: read_u64_le(buf, 48)?,
    })
}

fn checked_in_slice<'a>(ptr: *const u8, len: i64) -> Option<&'a [u8]> {
    if len < 0 {
        return None;
    }
    let n = usize::try_from(len).ok()?;
    if n == 0 {
        return Some(&[]);
    }
    if ptr.is_null() {
        return None;
    }
    Some(unsafe { slice::from_raw_parts(ptr, n) })
}

fn checked_out_slice<'a>(ptr: *mut u8, len: i64) -> Option<&'a mut [u8]> {
    if len < 0 {
        return None;
    }
    let n = usize::try_from(len).ok()?;
    if n == 0 {
        return Some(&mut []);
    }
    if ptr.is_null() {
        return None;
    }
    Some(unsafe { slice::from_raw_parts_mut(ptr, n) })
}

fn host_init_impl(abi_rev: u64, required_caps: u64, limits_bytes: &[u8]) -> i64 {
    if abi_rev != ABI_REVISION_V1 {
        return -1;
    }
    if (required_caps & !ALL_CAPS_V1) != 0 {
        return -2;
    }
    let Some(limits) = parse_limits(limits_bytes) else {
        return -3;
    };
    let mut slot = ACTIVE_HOST.lock();
    if slot.is_some() {
        // Single shared Tokio runtime instance per process.
        return -4;
    }
    let rt = match RtBuilder::new_multi_thread()
        .worker_threads(2)
        .max_blocking_threads(limits.max_blocking_threads as usize)
        .thread_name("idris-host-tokio")
        .enable_all()
        .build()
    {
        Ok(rt) => rt,
        Err(_) => return -5,
    };
    let id = NEXT_HOST_ID.fetch_add(1, Ordering::Relaxed);
    let core = Arc::new(HostCore {
        limits,
        shutting_down: AtomicBool::new(false),
        next_ticket: AtomicU64::new(1),
        tickets: Mutex::new(TicketTable::new()),
        shards: Mutex::new(HashMap::new()),
        t11_exchanges: Mutex::new(HashMap::new()),
        unknown_journal: Mutex::new(Vec::new()),
        stats: HostStatsCounters::new(),
        pg_pool: Arc::new(PgWarmPool::new(8)),
        http_mock: Arc::new(Mutex::new(None)),
        aws_mock: Arc::new(Mutex::new(None)),
    });
    *slot = Some(RuntimeHost { id, rt, core });
    id as i64
}

fn host_admit_impl(
    handle: u64,
    meta_bytes: &[u8],
    payload_bytes: &[u8],
    out_ticket: &mut [u8],
) -> i64 {
    let Some(meta) = parse_meta(meta_bytes) else {
        return RES_REFUSED_INVALID_GENERATION;
    };
    if meta.generation == 0 || out_ticket.len() < 16 {
        return RES_REFUSED_INVALID_GENERATION;
    }
    let guard = ACTIVE_HOST.lock();
    let Some(host) = guard.as_ref().filter(|h| h.id == handle) else {
        return RES_REFUSED_INVALID_GENERATION;
    };
    let core = Arc::clone(&host.core);
    if core.shutting_down.load(Ordering::Acquire) {
        core.stats.refused_overload.fetch_add(1, Ordering::Relaxed);
        return RES_REFUSED_OVERLOAD;
    }

    // Enforce payload & per-request byte budgets synchronously before copying.
    if (payload_bytes.len() as u64) > core.limits.max_payload_bytes
        || (payload_bytes.len() as u64) > meta.byte_budget
    {
        core.stats.refused_budget.fetch_add(1, Ordering::Relaxed);
        return RES_REFUSED_BUDGET_EXCEEDED;
    }

    // Handle op=10 (cancel_ticket) via reserved cancellation lane.
    if meta.op_tag == OP_CANCEL_TICKET {
        let Some(target_ticket) = read_u64_le(payload_bytes, 0) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        let Some(target_gen) = read_u64_le(payload_bytes, 8) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        drop(guard);
        return host_cancel_impl(handle, target_ticket, target_gen);
    }

    // Check admission cap (`maxInFlightRequests`).
    let cur_in_flight = core.stats.in_flight.load(Ordering::Acquire);
    if cur_in_flight >= core.limits.max_in_flight {
        core.stats.refused_overload.fetch_add(1, Ordering::Relaxed);
        return RES_REFUSED_OVERLOAD;
    }

    // Copy owned payload bytes synchronously into Rust heap (std::alloc::System).
    // No Idris heap reference ever crosses into Tokio!
    let owned_payload = payload_bytes.to_vec();

    // Pre-dispatch T11 atomic exchange-ceiling check for PostgreSQL pipeline ops!
    let mut pg_exchanges_used: u64 = 0;
    let mut t11_reserved: Option<Arc<AtomicU64>> = None;
    let mut is_external_write = false;
    if meta.op_tag == OP_PG_PIPELINE_EXCHANGE {
        if let Ok(req) = serde_json::from_slice::<PgPipelineRequest>(&owned_payload) {
            is_external_write = req.is_write;
            if req.action == "pipeline" {
                if meta.request_id == 0 {
                    core.stats.refused_budget.fetch_add(1, Ordering::Relaxed);
                    return RES_REFUSED_BUDGET_EXCEEDED;
                }
                let counter = core.t11_counter(meta.request_id);
                // Atomically reserve one exchange BEFORE wire dispatch!
                let prev = counter.fetch_add(1, Ordering::SeqCst);
                let next = prev + 1;
                if next > meta.t11_exchange_ceiling {
                    // Roll back the failed increment so the counter stays at the observed ceiling.
                    counter.fetch_sub(1, Ordering::SeqCst);
                    core.stats.refused_budget.fetch_add(1, Ordering::Relaxed);
                    return RES_REFUSED_BUDGET_EXCEEDED;
                }
                pg_exchanges_used = next;
                t11_reserved = Some(counter);
            }
        }
    } else if meta.op_tag == OP_AWS_S3_OP || meta.op_tag == OP_AWS_SQS_OP || meta.op_tag == OP_AWS_ECS_OP {
        is_external_write = true;
    }

    let ticket_id = core.next_ticket.fetch_add(1, Ordering::Relaxed);
    {
        let mut tbl = core.tickets.lock();
        if tbl.live.len() as u64 >= core.limits.max_in_flight {
            if let Some(counter) = t11_reserved {
                counter.fetch_sub(1, Ordering::SeqCst);
            }
            core.stats.refused_overload.fetch_add(1, Ordering::Relaxed);
            return RES_REFUSED_OVERLOAD;
        }
        tbl.live.insert(
            ticket_id,
            LiveTicket {
                owner_shard: meta.owner_shard,
                generation: meta.generation,
                request_id: meta.request_id,
                op_tag: meta.op_tag,
                is_external_write,
                cancelled: false,
                terminal_enqueued: false,
                handle: None,
            },
        );
    }
    core.stats.admitted.fetch_add(1, Ordering::Relaxed);
    core.stats.in_flight.fetch_add(1, Ordering::Relaxed);

    write_u64_le(out_ticket, 0, ticket_id);
    write_u64_le(out_ticket, 8, meta.generation);

    let core_task = Arc::clone(&core);
    let jh = host.rt.spawn(async move {
        let fut = CatchUnwindFuture(Box::pin(execute_op(
            Arc::clone(&core_task),
            ticket_id,
            meta,
            owned_payload,
            pg_exchanges_used,
        )));
        let panic_ev = || CompletionEvent {
            result_tag: RES_TRANSPORT_ERROR,
            ticket_id,
            generation: meta.generation,
            request_id: meta.request_id,
            pg_exchanges_used,
            detail_code: 99,
            terminal: true,
            body: b"host_panic_contained".to_vec(),
        };
        let outcome = if meta.deadline_ms > 0 {
            match tokio::time::timeout(Duration::from_millis(meta.deadline_ms), fut).await {
                Ok(Ok(ev)) => ev,
                Ok(Err(())) => panic_ev(),
                Err(_) => {
                    if is_external_write {
                        core_task.unknown_journal.lock().push((
                            ticket_id,
                            meta.request_id,
                            meta.op_tag,
                            "deadline expired during external write".to_owned(),
                        ));
                        core_task
                            .stats
                            .unknown_effects_journaled
                            .fetch_add(1, Ordering::Relaxed);
                        CompletionEvent {
                            result_tag: RES_COMMIT_UNKNOWN,
                            ticket_id,
                            generation: meta.generation,
                            request_id: meta.request_id,
                            pg_exchanges_used,
                            detail_code: 0,
                            terminal: true,
                            body: b"commit_unknown: deadline expired".to_vec(),
                        }
                    } else {
                        CompletionEvent {
                            result_tag: RES_CANCELLED,
                            ticket_id,
                            generation: meta.generation,
                            request_id: meta.request_id,
                            pg_exchanges_used,
                            detail_code: 0,
                            terminal: true,
                            body: b"deadline expired".to_vec(),
                        }
                    }
                }
            }
        } else {
            match fut.await {
                Ok(ev) => ev,
                Err(()) => panic_ev(),
            }
        };
        if outcome.result_tag == RES_OK {
            core_task.stats.completed.fetch_add(1, Ordering::Relaxed);
        }
        core_task.deliver(outcome);
    });

    {
        let mut tbl = core.tickets.lock();
        if let Some(t) = tbl.live.get_mut(&ticket_id) {
            if t.cancelled {
                jh.abort();
            } else {
                t.handle = Some(jh);
            }
        } else {
            jh.abort();
        }
    }

    RES_OK
}

async fn execute_op(
    core: Arc<HostCore>,
    ticket_id: u64,
    meta: RequestMeta,
    payload: Vec<u8>,
    pg_exchanges_used: u64,
) -> CompletionEvent {
    let ok_ev = |body: Vec<u8>, detail: u64| CompletionEvent {
        result_tag: RES_OK,
        ticket_id,
        generation: meta.generation,
        request_id: meta.request_id,
        pg_exchanges_used,
        detail_code: detail,
        terminal: true,
        body,
    };
    let err_ev = |tag: i64, msg: String| CompletionEvent {
        result_tag: tag,
        ticket_id,
        generation: meta.generation,
        request_id: meta.request_id,
        pg_exchanges_used,
        detail_code: 0,
        terminal: true,
        body: msg.into_bytes(),
    };

    match meta.op_tag {
        OP_HTTP_REQUEST_ACCEPT | OP_HTTP_RESPONSE_SEND => {
            let req: HttpOpPayload = match serde_json::from_slice(&payload) {
                Ok(r) => r,
                Err(e) => return err_ev(RES_TRANSPORT_ERROR, format!("invalid http payload: {e}")),
            };
            match req.action.as_str() {
                "start_mock_server" => match LoopbackHttpServer::start().await {
                    Ok(srv) => {
                        let addr = srv.addr.to_string();
                        *core.http_mock.lock() = Some(srv);
                        ok_ev(addr.into_bytes(), 200)
                    }
                    Err(e) => err_ev(RES_TRANSPORT_ERROR, e),
                },
                "stop_mock_server" => {
                    if let Some(mut srv) = core.http_mock.lock().take() {
                        srv.stop();
                    }
                    ok_ev(b"stopped".to_vec(), 200)
                }
                "request" => {
                    match http_ops::send_http1(
                        &req.addr,
                        if req.method.is_empty() { "GET" } else { &req.method },
                        if req.path.is_empty() { "/" } else { &req.path },
                        &req.headers,
                        req.body.as_bytes(),
                        meta.request_id,
                        meta.byte_budget as usize,
                    )
                    .await
                    {
                        Ok(rep) => {
                            let status = rep.status as u64;
                            ok_ev(serde_json::to_vec(&rep).unwrap_or_default(), status)
                        }
                        Err(e) => err_ev(RES_TRANSPORT_ERROR, e),
                    }
                }
                other => err_ev(RES_TRANSPORT_ERROR, format!("unknown http action {other}")),
            }
        }
        OP_HTTP_SSE_EMIT => {
            let req: HttpOpPayload = match serde_json::from_slice(&payload) {
                Ok(r) => r,
                Err(e) => return err_ev(RES_TRANSPORT_ERROR, format!("invalid sse payload: {e}")),
            };
            let max_buf = core.limits.max_buffered_bytes_per_stream as usize;
            let res = http_ops::run_sse_stream(req.chunks, req.chunk_bytes, max_buf, |chunk| {
                // Deliver bounded credit + chunk events before terminal ok.
                core.deliver(CompletionEvent {
                    result_tag: RES_CHUNK,
                    ticket_id,
                    generation: meta.generation,
                    request_id: meta.request_id,
                    pg_exchanges_used: 0,
                    detail_code: chunk.len() as u64,
                    terminal: false,
                    body: chunk,
                });
                Ok(())
            })
            .await;
            match res {
                Ok(total) => ok_ev(format!("{{\"streamBytes\":{total}}}").into_bytes(), total),
                Err(e) => err_ev(RES_REFUSED_BUDGET_EXCEEDED, e),
            }
        }
        OP_PG_PIPELINE_EXCHANGE => {
            let req: PgPipelineRequest = match serde_json::from_slice(&payload) {
                Ok(r) => r,
                Err(e) => return err_ev(RES_TRANSPORT_ERROR, format!("invalid pg payload: {e}")),
            };
            if req.action == "warmup" {
                return match core.pg_pool.warmup(&req).await {
                    Ok(was_warm) => ok_ev(
                        format!("{{\"warmed\":true,\"reused\":{was_warm}}}").into_bytes(),
                        1,
                    ),
                    Err(e) => err_ev(RES_TRANSPORT_ERROR, e),
                };
            }
            core.stats.pg_wire_exchanges.fetch_add(1, Ordering::Relaxed);
            match core.pg_pool.execute_pipeline(meta.request_id, &req).await {
                Ok(rep) => {
                    let total_rows: u64 = rep.results.iter().map(|r| r.rows.len() as u64).sum();
                    ok_ev(serde_json::to_vec(&rep).unwrap_or_default(), total_rows)
                }
                Err(PgError::CommitUnknown(msg)) => {
                    core.unknown_journal.lock().push((
                        ticket_id,
                        meta.request_id,
                        meta.op_tag,
                        msg.clone(),
                    ));
                    core.stats
                        .unknown_effects_journaled
                        .fetch_add(1, Ordering::Relaxed);
                    err_ev(RES_COMMIT_UNKNOWN, msg)
                }
                Err(PgError::Server(msg)) | Err(PgError::Transport(msg)) => {
                    err_ev(RES_TRANSPORT_ERROR, msg)
                }
            }
        }
        OP_PIJUL_BLOCKING_OP => {
            let req: PijulOpPayload = match serde_json::from_slice(&payload) {
                Ok(r) => r,
                Err(e) => return err_ev(RES_TRANSPORT_ERROR, format!("invalid pijul payload: {e}")),
            };
            // Always run blocking Pijul library work on the bounded blocking pool!
            let joined = tokio::task::spawn_blocking(move || pijul_ops::run_direct_pijul(req)).await;
            match joined {
                Ok(Ok(rep)) => {
                    let count = rep.composed_files.len() as u64;
                    ok_ev(serde_json::to_vec(&rep).unwrap_or_default(), count)
                }
                Ok(Err(e)) => err_ev(RES_TRANSPORT_ERROR, e),
                Err(e) => err_ev(RES_TRANSPORT_ERROR, format!("blocking pool join: {e}")),
            }
        }
        OP_AWS_S3_OP | OP_AWS_SQS_OP | OP_AWS_ECS_OP => {
            let req: AwsOpPayload = match serde_json::from_slice(&payload) {
                Ok(r) => r,
                Err(e) => return err_ev(RES_TRANSPORT_ERROR, format!("invalid aws payload: {e}")),
            };
            if req.action == "start_mock_aws" {
                return match LoopbackAwsMock::start().await {
                    Ok(srv) => {
                        let addr = srv.addr.to_string();
                        *core.aws_mock.lock() = Some(srv);
                        ok_ev(addr.into_bytes(), 200)
                    }
                    Err(e) => err_ev(RES_TRANSPORT_ERROR, e),
                };
            }
            if req.action == "stop_mock_aws" {
                if let Some(mut srv) = core.aws_mock.lock().take() {
                    srv.stop();
                }
                return ok_ev(b"stopped".to_vec(), 200);
            }
            match aws_ops::execute_aws_op(&req, meta.request_id, meta.byte_budget as usize).await {
                Ok(rep) => {
                    let st = rep.status as u64;
                    ok_ev(serde_json::to_vec(&rep).unwrap_or_default(), st)
                }
                Err(e) => err_ev(RES_TRANSPORT_ERROR, e),
            }
        }
        OP_CHECKER_SNAPSHOT_OP => {
            let text = String::from_utf8_lossy(&payload);
            if text == "trigger_panic" {
                panic!("intentional host panic containment test");
            } else if let Some(ms_str) = text.strip_prefix("sleep_ms:") {
                let ms: u64 = ms_str.trim().parse().unwrap_or(50);
                tokio::time::sleep(Duration::from_millis(ms)).await;
                ok_ev(format!("slept:{ms}").into_bytes(), ms)
            } else {
                ok_ev(payload, 1)
            }
        }
        other => err_ev(RES_TRANSPORT_ERROR, format!("unknown op_tag {other}")),
    }
}

fn host_cancel_impl(handle: u64, ticket_id: u64, generation: u64) -> i64 {
    let guard = ACTIVE_HOST.lock();
    let Some(host) = guard.as_ref().filter(|h| h.id == handle) else {
        return RES_REFUSED_INVALID_GENERATION;
    };
    let core = Arc::clone(&host.core);
    let cancel_event = {
        let mut tbl = core.tickets.lock();
        if tbl.retired.contains(&(ticket_id, generation)) {
            core.stats.refused_gen.fetch_add(1, Ordering::Relaxed);
            return RES_REFUSED_INVALID_GENERATION;
        }
        if tbl.cancel_in_flight >= core.limits.reserved_cancel_capacity {
            core.stats.refused_overload.fetch_add(1, Ordering::Relaxed);
            return RES_REFUSED_OVERLOAD;
        }
        let Some(ticket) = tbl.live.get_mut(&ticket_id) else {
            core.stats.refused_gen.fetch_add(1, Ordering::Relaxed);
            return RES_REFUSED_INVALID_GENERATION;
        };
        if ticket.generation != generation {
            core.stats.refused_gen.fetch_add(1, Ordering::Relaxed);
            return RES_REFUSED_INVALID_GENERATION;
        }
        if ticket.terminal_enqueued {
            // Committed terminal result already beat cancellation.
            return RES_OK;
        }
        ticket.cancelled = true;
        ticket.terminal_enqueued = true;
        if let Some(jh) = ticket.handle.take() {
            jh.abort();
        }
        if ticket.is_external_write {
            core.unknown_journal.lock().push((
                ticket_id,
                ticket.request_id,
                ticket.op_tag,
                "cancelled during external write".to_owned(),
            ));
            core.stats
                .unknown_effects_journaled
                .fetch_add(1, Ordering::Relaxed);
        }
        let ev = CompletionEvent {
            result_tag: RES_CANCELLED,
            ticket_id,
            generation,
            request_id: ticket.request_id,
            pg_exchanges_used: 0,
            detail_code: 0,
            terminal: true,
            body: b"cancelled".to_vec(),
        };
        let owner = ticket.owner_shard;
        tbl.cancel_in_flight += 1;
        tbl.cancel_in_flight -= 1;
        core.stats.cancelled.fetch_add(1, Ordering::Relaxed);
        (owner, ev)
    };
    core.shard_queue(cancel_event.0).push(cancel_event.1);
    RES_CANCELLED
}

fn host_poll_impl(
    handle: u64,
    owner_shard: u64,
    wait_ms: u64,
    out_hdr: &mut [u8],
    out_body: &mut [u8],
) -> i64 {
    if out_hdr.len() < 56 {
        return RES_REFUSED_INVALID_GENERATION;
    }
    let core = {
        let guard = ACTIVE_HOST.lock();
        let Some(host) = guard.as_ref().filter(|h| h.id == handle) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        Arc::clone(&host.core)
    };
    let q = core.shard_queue(owner_shard);
    loop {
        let Some(ev) = q.pop_wait(wait_ms) else {
            return RES_NONE;
        };
        // Enforce generation fence & single retirement at delivery!
        let valid = {
            let mut tbl = core.tickets.lock();
            if tbl.retired.contains(&(ev.ticket_id, ev.generation)) {
                false
            } else if ev.terminal {
                if let Some(t) = tbl.live.remove(&ev.ticket_id) {
                    if t.generation == ev.generation {
                        tbl.retired.insert((ev.ticket_id, ev.generation));
                        core.stats.in_flight.fetch_sub(1, Ordering::Relaxed);
                        core.stats.retired.fetch_add(1, Ordering::Relaxed);
                        true
                    } else {
                        tbl.live.insert(ev.ticket_id, t);
                        false
                    }
                } else {
                    false
                }
            } else {
                tbl.live
                    .get(&ev.ticket_id)
                    .is_some_and(|t| t.generation == ev.generation)
            }
        };
        if !valid {
            // Stale completion for retired generation discarded silently.
            continue;
        }
        let copy_len = ev.body.len().min(out_body.len());
        out_body[..copy_len].copy_from_slice(&ev.body[..copy_len]);
        write_u64_le(out_hdr, 0, ev.result_tag as u64);
        write_u64_le(out_hdr, 8, ev.ticket_id);
        write_u64_le(out_hdr, 16, ev.generation);
        write_u64_le(out_hdr, 24, ev.request_id);
        write_u64_le(out_hdr, 32, ev.body.len() as u64);
        write_u64_le(out_hdr, 40, ev.pg_exchanges_used);
        write_u64_le(out_hdr, 48, ev.detail_code);
        return ev.result_tag;
    }
}

fn host_stats_impl(handle: u64, out_stats: &mut [u8]) -> i64 {
    if out_stats.len() < 80 {
        return RES_REFUSED_INVALID_GENERATION;
    }
    let guard = ACTIVE_HOST.lock();
    let Some(host) = guard.as_ref().filter(|h| h.id == handle) else {
        return RES_REFUSED_INVALID_GENERATION;
    };
    let s = &host.core.stats;
    write_u64_le(out_stats, 0, s.admitted.load(Ordering::Acquire));
    write_u64_le(out_stats, 8, s.in_flight.load(Ordering::Acquire));
    write_u64_le(out_stats, 16, s.completed.load(Ordering::Acquire));
    write_u64_le(out_stats, 24, s.cancelled.load(Ordering::Acquire));
    write_u64_le(out_stats, 32, s.retired.load(Ordering::Acquire));
    write_u64_le(out_stats, 40, s.refused_overload.load(Ordering::Acquire));
    write_u64_le(out_stats, 48, s.refused_budget.load(Ordering::Acquire));
    write_u64_le(out_stats, 56, s.refused_gen.load(Ordering::Acquire));
    write_u64_le(out_stats, 64, s.pg_wire_exchanges.load(Ordering::Acquire));
    write_u64_le(
        out_stats,
        72,
        s.unknown_effects_journaled.load(Ordering::Acquire),
    );
    RES_OK
}

fn host_shutdown_impl(handle: u64, drain_timeout_ms: u64) -> i64 {
    let host = {
        let mut slot = ACTIVE_HOST.lock();
        if slot.as_ref().is_none_or(|h| h.id != handle) {
            return -1;
        }
        slot.take().unwrap()
    };
    host.core.shutting_down.store(true, Ordering::Release);
    if let Some(mut srv) = host.core.http_mock.lock().take() {
        srv.stop();
    }
    if let Some(mut srv) = host.core.aws_mock.lock().take() {
        srv.stop();
    }
    {
        let mut tbl = host.core.tickets.lock();
        let drained: Vec<_> = tbl.live.drain().collect();
        for (tid, mut t) in drained {
            if let Some(jh) = t.handle.take() {
                jh.abort();
            }
            if t.is_external_write && !t.terminal_enqueued {
                host.core.unknown_journal.lock().push((
                    tid,
                    t.request_id,
                    t.op_tag,
                    "shutdown drained unfinished external write".to_owned(),
                ));
                host.core
                    .stats
                    .unknown_effects_journaled
                    .fetch_add(1, Ordering::Relaxed);
            }
            tbl.retired.insert((tid, t.generation));
            host.core.stats.retired.fetch_add(1, Ordering::Relaxed);
        }
        host.core.stats.in_flight.store(0, Ordering::Release);
    }
    let journaled = host.core.unknown_journal.lock().len() as i64;
    host.rt
        .shutdown_timeout(Duration::from_millis(drain_timeout_ms.max(50)));
    journaled
}

// ---------------------------------------------------------------------------
// Closed 7-Symbol Sealed C-ABI Surface (`r2i_bbef2850..._*`)
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub extern "C" fn r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_contractDigestPrefix() -> u64 {
    CONTRACT_DIGEST_PREFIX
}

#[unsafe(no_mangle)]
pub extern "C" fn r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostInit(
    abi_rev: u64,
    required_caps: u64,
    limits_ptr: *const u8,
    limits_len: i64,
) -> i64 {
    panic::catch_unwind(AssertUnwindSafe(|| {
        let Some(limits) = checked_in_slice(limits_ptr, limits_len) else {
            return -3;
        };
        host_init_impl(abi_rev, required_caps, limits)
    }))
    .unwrap_or(-99)
}

#[unsafe(no_mangle)]
pub extern "C" fn r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostAdmit(
    handle: u64,
    meta_ptr: *const u8,
    meta_len: i64,
    payload_ptr: *const u8,
    payload_len: i64,
    out_ticket_ptr: *mut u8,
    out_ticket_len: i64,
) -> i64 {
    panic::catch_unwind(AssertUnwindSafe(|| {
        let Some(meta) = checked_in_slice(meta_ptr, meta_len) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        let Some(payload) = checked_in_slice(payload_ptr, payload_len) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        let Some(out_ticket) = checked_out_slice(out_ticket_ptr, out_ticket_len) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        host_admit_impl(handle, meta, payload, out_ticket)
    }))
    .unwrap_or(RES_TRANSPORT_ERROR)
}

#[unsafe(no_mangle)]
pub extern "C" fn r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostCancel(
    handle: u64,
    ticket_id: u64,
    generation: u64,
) -> i64 {
    panic::catch_unwind(AssertUnwindSafe(|| host_cancel_impl(handle, ticket_id, generation)))
        .unwrap_or(RES_TRANSPORT_ERROR)
}

#[unsafe(no_mangle)]
pub extern "C" fn r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostPoll(
    handle: u64,
    owner_shard: u64,
    wait_ms: u64,
    out_hdr_ptr: *mut u8,
    out_hdr_len: i64,
    out_body_ptr: *mut u8,
    out_body_cap: i64,
) -> i64 {
    panic::catch_unwind(AssertUnwindSafe(|| {
        let Some(out_hdr) = checked_out_slice(out_hdr_ptr, out_hdr_len) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        let Some(out_body) = checked_out_slice(out_body_ptr, out_body_cap) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        host_poll_impl(handle, owner_shard, wait_ms, out_hdr, out_body)
    }))
    .unwrap_or(RES_TRANSPORT_ERROR)
}

#[unsafe(no_mangle)]
pub extern "C" fn r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostStats(
    handle: u64,
    out_stats_ptr: *mut u8,
    out_stats_len: i64,
) -> i64 {
    panic::catch_unwind(AssertUnwindSafe(|| {
        let Some(out_stats) = checked_out_slice(out_stats_ptr, out_stats_len) else {
            return RES_REFUSED_INVALID_GENERATION;
        };
        host_stats_impl(handle, out_stats)
    }))
    .unwrap_or(RES_TRANSPORT_ERROR)
}

#[unsafe(no_mangle)]
pub extern "C" fn r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostShutdown(
    handle: u64,
    drain_timeout_ms: u64,
) -> i64 {
    panic::catch_unwind(AssertUnwindSafe(|| {
        host_shutdown_impl(handle, drain_timeout_ms)
    }))
    .unwrap_or(-99)
}
