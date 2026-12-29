// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! An explicit batch fixes the piece extent. The owner reserves output
//! links before publication and retains the input until all claims drain.
//! Every contract or admission refusal returns a fallible `OrderedOutcome`
//! instead of terminating the process.

use super::{
    Hooks, Launch, Request, Shard, Start, admission, idris_rt_shard_attach,
    idris_rt_shard_primary, idris_rt_shard_publish, idris_rt_shard_pull,
    idris_rt_shard_ready, idris_rt_shard_shutdown,
    idris_rt_shard_submit_all, pull, require,
};
use core::{
    ffi::c_void,
    mem::MaybeUninit,
    ptr::{self, NonNull, null_mut},
    sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst},
};

unsafe extern "C" {
    fn idris_rt_allocate(bytes: usize) -> *mut u8;
    fn idris_rt_cell(bytes: i64) -> *mut u8;
    fn idris_rt_release(base: *mut u8);
    fn idris_rt_out_of_memory() -> !;
    pub(super) fn idris_rt_reactor_attach() -> i32;
    pub(super) fn idris_rt_shard_detach();
    fn idris_rt_domain_stack() -> u64;
    #[cfg(target_os = "linux")]
    fn idris_rt_domain_affinity(
        rt: *mut c_void,
        enter: Option<unsafe extern "C" fn(*mut c_void) -> i32>,
        leave: Option<unsafe extern "C" fn(*mut c_void) -> i32>,
    );
}

#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedStatus {
    Ok = 0,
    WidthRefused = 1,
    DuplicateRoot = 2,
    BusyDomain = 3,
    AttachFailed = 4,
    Cancelled = 5,
    InvalidContract = 6,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct OrderedOutcome {
    pub status: u32,
    pub errno: i32,
    pub value: u64,
    pub runner: *mut Runner,
    pub executed_home: u32,
    pub worker_tid: u64,
    pub reason: *const u8,
    pub reason_len: usize,
}

impl OrderedOutcome {
    const fn ok(runner: *mut Runner) -> Self {
        Self {
            status: OrderedStatus::Ok as u32,
            errno: 0,
            value: 0,
            runner,
            executed_home: 0,
            worker_tid: 0,
            reason: ptr::null(),
            reason_len: 0,
        }
    }

    const fn value(value: u64, executed_home: u32, worker_tid: u64) -> Self {
        Self {
            status: OrderedStatus::Ok as u32,
            errno: 0,
            value,
            runner: null_mut(),
            executed_home,
            worker_tid,
            reason: ptr::null(),
            reason_len: 0,
        }
    }

    fn refused(status: OrderedStatus, reason: &str, errno: i32) -> Self {
        Self {
            status: status as u32,
            errno,
            value: 0,
            runner: null_mut(),
            executed_home: 0,
            worker_tid: 0,
            reason: reason.as_ptr(),
            reason_len: reason.len(),
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct OrderedCounters {
    pub homes_executed: u64,
    pub distinct_threads: u64,
    pub paid_allocs: u64,
    pub cleanups: u64,
    pub accepted_calls: u64,
    pub denied_calls: u64,
}

static ACTIVE_ROOT: AtomicBool = AtomicBool::new(false);
static CHECKED_STACK: AtomicU64 = AtomicU64::new(0);
static HOMES_EXECUTED: AtomicU64 = AtomicU64::new(0);
static DISTINCT_THREADS: AtomicU64 = AtomicU64::new(0);
static PAID_ALLOCS: AtomicU64 = AtomicU64::new(0);
static CLEANUPS: AtomicU64 = AtomicU64::new(0);
static ACCEPTED_CALLS: AtomicU64 = AtomicU64::new(0);
static DENIED_CALLS: AtomicU64 = AtomicU64::new(0);

const MAX_TRACKED_TIDS: usize = 64;
static SEEN_TIDS: [AtomicU64; MAX_TRACKED_TIDS] = [const { AtomicU64::new(0) }; MAX_TRACKED_TIDS];

fn current_tid() -> u64 {
    let raw = unsafe { libc::pthread_self() } as usize as u64;
    if raw == 0 { 1 } else { raw }
}

fn record_tid(tid: u64) {
    for slot in &SEEN_TIDS {
        let cur = slot.load(SeqCst);
        if cur == tid {
            return;
        }
        if cur == 0 {
            match slot.compare_exchange(0, tid, SeqCst, SeqCst) {
                Ok(_) => {
                    DISTINCT_THREADS.fetch_add(1, SeqCst);
                    return;
                }
                Err(existing) if existing == tid => return,
                Err(_) => continue,
            }
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_ordered_reset_counters() {
    HOMES_EXECUTED.store(0, SeqCst);
    DISTINCT_THREADS.store(0, SeqCst);
    PAID_ALLOCS.store(0, SeqCst);
    CLEANUPS.store(0, SeqCst);
    ACCEPTED_CALLS.store(0, SeqCst);
    DENIED_CALLS.store(0, SeqCst);
    for slot in &SEEN_TIDS {
        slot.store(0, SeqCst);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_counters(out: *mut OrderedCounters) {
    if !out.is_null() {
        unsafe {
            out.write(OrderedCounters {
                homes_executed: HOMES_EXECUTED.load(SeqCst),
                distinct_threads: DISTINCT_THREADS.load(SeqCst),
                paid_allocs: PAID_ALLOCS.load(SeqCst),
                cleanups: CLEANUPS.load(SeqCst),
                accepted_calls: ACCEPTED_CALLS.load(SeqCst),
                denied_calls: DENIED_CALLS.load(SeqCst),
            });
        }
    }
}

// A subprocess inherits the launching thread's affinity. Lend the original
// mask only for process creation, then immediately reapply the primary pin.
#[cfg(target_os = "linux")]
unsafe extern "C" fn place<const INHERITED: bool>(raw: *mut c_void) -> i32 {
    unsafe { &*raw.cast::<super::Runtime>() }.lease.as_ref().map_or(0, |lease| lease.place(INHERITED))
}

// An interval of a list, or an addressed request: its value travels in
// `first` and its result in `head`. The first 5 fields match the leaf ABI.
#[repr(C)]
pub struct Piece {
    capture: *const u8,
    first: *const u8,
    stop: *const u8,
    head: *mut u8,
    family: u32,
    completed: u32,
    executed_home: u32,
    worker_tid: u64,
}

// Only the owner grows the index. Publication freezes it until the
// scope retires, so no thief holds a pointer across a relocation.
struct Pieces {
    base: *mut Piece,
    len: usize,
    capacity: usize,
}

impl Pieces {
    fn new() -> Self {
        Self { base: null_mut(), len: 0, capacity: 0 }
    }

    fn push(&mut self, item: Piece) {
        if self.len == self.capacity {
            let limit = isize::MAX as usize / size_of::<Piece>();
            if self.len == limit {
                unsafe { idris_rt_out_of_memory() }
            }
            self.capacity = (self.capacity * 2).clamp(1, limit);
            unsafe {
                let larger = idris_rt_allocate(self.capacity * size_of::<Piece>()).cast::<Piece>();
                if self.len != 0 {
                    larger.copy_from_nonoverlapping(self.base, self.len);
                    idris_rt_release(self.base.cast());
                }
                self.base = larger;
            }
        }
        unsafe { self.base.add(self.len).write(item) };
        self.len += 1;
    }
}

impl Drop for Pieces {
    fn drop(&mut self) {
        if !self.base.is_null() {
            unsafe { idris_rt_release(self.base.cast()) }
        }
    }
}

// Only the caller of a nonempty submission has an epoch to release.
enum Dispatch {
    Worker(*mut Shard),
    Submitted(*mut Shard, u64),
    Drained,
}

// Only the caller holds a result and owns its pieces until it takes the
// result. Neither a later grant nor a closed domain can reach them.
enum Destination {
    Worker,
    Register(Pieces),
    List { pieces: Pieces, root: *mut u8 },
}

pub struct Runner {
    dispatch: Dispatch,
    token: u64,
    last_piece: *mut Piece,
    destination: Destination,
}

unsafe fn runner(dispatch: Dispatch, destination: Destination) -> *mut Runner {
    unsafe {
        let r = idris_rt_allocate(size_of::<Runner>()).cast::<Runner>();
        r.write(Runner { dispatch, token: 0, last_piece: null_mut(), destination });
        r
    }
}

// A nonempty submission must have drained before the owner takes its result.
unsafe fn take(r: *mut Runner) -> Destination {
    let Runner { dispatch: Dispatch::Drained, destination, .. } = (unsafe { r.read() })
        else { unsafe { libc::abort() } };
    destination
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_attach(arg: *mut c_void) -> *mut Runner {
    unsafe {
        let shard = idris_rt_shard_attach(arg);
        if shard.is_null() {
            return null_mut();
        }
        // Admission must cover the dispatcher itself. A worker owns this
        // slot from attachment until its thread has left the pull loop.
        let r = &raw mut (*exchange(shard)).runner;
        r.write(Runner {
            dispatch: Dispatch::Worker(shard),
            token: 0,
            last_piece: null_mut(),
            destination: Destination::Worker,
        });
        let attached = idris_rt_reactor_attach() == 0;
        if !idris_rt_shard_ready(shard, attached) {
            if attached {
                idris_rt_shard_detach();
            }
            return null_mut();
        }
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_leave(r: *mut Runner) {
    if !r.is_null() {
        unsafe {
            let Destination::Worker = take(r) else { libc::abort() };
            idris_rt_shard_detach();
        }
    }
}

// The root owns the only slot. Its value borrows the primary's storage
// until close, so neither worker creation nor a fresh grant is a job argument.
#[derive(Clone, Copy)]
pub struct Domain {
    owner: NonNull<Shard>,
    greatest_home: u32,
}

unsafe extern "C" fn worker_stack() -> u64 {
    match CHECKED_STACK.load(SeqCst) {
        0 => unsafe { idris_rt_domain_stack() },
        bytes => bytes,
    }
}

fn deny(status: OrderedStatus, reason: &str, errno: i32) -> OrderedOutcome {
    DENIED_CALLS.fetch_add(1, SeqCst);
    OrderedOutcome::refused(status, reason, errno)
}

fn deny_open(status: OrderedStatus, reason: &str, errno: i32) -> OrderedOutcome {
    ACTIVE_ROOT.store(false, SeqCst);
    deny(status, reason, errno)
}

// The executable supplies both sides of the checked contract before user
// code starts. The primary participates even when there are no addressed jobs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_open(
    slot: *mut *mut Domain, entry: Option<Start>, grant: u32, width: u32, greatest_home: u32,
) -> OrderedOutcome {
    unsafe {
        let Some(slot) = slot.as_mut() else {
            return deny(OrderedStatus::InvalidContract, "missing ordered domain slot", 0);
        };
        if !slot.is_null() {
            return deny(OrderedStatus::DuplicateRoot, "ordered domain already open", 0);
        }
        if ACTIVE_ROOT.compare_exchange(false, true, SeqCst, SeqCst).is_err() {
            return deny(OrderedStatus::DuplicateRoot, "ordered domain already open", 0);
        }
        let Some(entry) = entry else {
            return deny_open(OrderedStatus::InvalidContract, "missing ordered worker entry", 0);
        };
        if width == 0 {
            return deny_open(OrderedStatus::WidthRefused, "zero ordered width", 0);
        }
        if grant == 0 {
            return deny_open(OrderedStatus::WidthRefused, "missing ordered domain grant", 0);
        }
        if width != grant {
            return deny_open(OrderedStatus::WidthRefused, "ordered width differs from grant", 0);
        }
        if greatest_home >= width {
            return deny_open(OrderedStatus::WidthRefused, "ordered home outside requested width", 0);
        }
        let stack_bytes = idris_rt_domain_stack();
        if stack_bytes == 0 {
            return deny_open(OrderedStatus::InvalidContract, "missing ordered worker stack bound", 0);
        }
        CHECKED_STACK.store(stack_bytes, SeqCst);

        let request = Request { workers: width, minimum: width, ..Request::default() };
        let hooks = Hooks {
            start_thread: None, stack_bytes: Some(worker_stack),
            scratch_bytes: super::DEFAULT_SCRATCH, create_thread: None,
        };
        let (rt, _) = match admission::start(request, hooks, Launch::Native(entry)) {
            Ok(pair) => pair,
            Err(a) => {
                // Keep the process OOM contract distinct from resource refusal.
                if a.refusal == 6 || a.error == libc::ENOMEM {
                    ACTIVE_ROOT.store(false, SeqCst);
                    idris_rt_out_of_memory();
                }
                let st = match a.refusal {
                    2 | 3 | 4 | 5 => OrderedStatus::WidthRefused,
                    _ => OrderedStatus::AttachFailed,
                };
                return deny_open(st, a.reason(), a.error);
            }
        };
        let owner = NonNull::new(idris_rt_shard_primary(rt)).unwrap_or_else(|| libc::abort());
        require(owner.as_ref().count == width);
        #[cfg(target_os = "linux")]
        idris_rt_domain_affinity(rt.cast(), Some(place::<true>), Some(place::<false>));
        let domain = &raw mut (*exchange(owner.as_ptr())).domain;
        domain.write(Domain { owner, greatest_home });
        *slot = domain;
        OrderedOutcome::ok(null_mut())
    }
}

unsafe fn domain(slot: *const *mut Domain) -> Result<Domain, OrderedOutcome> {
    // Calls before open and after close have no admission to borrow.
    let Some(d) = (unsafe { slot.as_ref().and_then(|p| p.as_ref()) }) else {
        return Err(deny(OrderedStatus::InvalidContract, "ordered domain is not open", 0));
    };
    let rt = unsafe { d.owner.as_ref().rt };
    require(unsafe { idris_rt_shard_primary(rt) } == d.owner.as_ptr());
    // The owner alone opens and retires a scope. Idle here is idle until
    // it submits, so a refusal has reserved no output and closed nothing.
    if !unsafe { &*rt }.pool.0.lock().scope.closed() {
        return Err(deny(OrderedStatus::BusyDomain, "ordered domain is busy", 0));
    }
    Ok(*d)
}

unsafe fn primary(slot: *const *mut Domain, width: u32, home: u32) -> Result<*mut Shard, OrderedOutcome> {
    let d = unsafe { domain(slot)? };
    // A call can carry a dynamic home. Check its actual value before
    // reserving output or exposing a descriptor to another thread.
    if width != unsafe { d.owner.as_ref().count } {
        return Err(deny(OrderedStatus::WidthRefused, "ordered call width differs from grant", 0));
    }
    if home > d.greatest_home {
        return Err(deny(OrderedStatus::WidthRefused, "ordered home outside admitted range", 0));
    }
    Ok(d.owner.as_ptr())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_close(slot: *mut *mut Domain) -> OrderedOutcome {
    unsafe {
        let rt = match domain(slot) {
            Ok(d) => d.owner.as_ref().rt,
            Err(err) => return err,
        };
        slot.write(null_mut());
        CHECKED_STACK.store(0, SeqCst);
        #[cfg(target_os = "linux")]
        idris_rt_domain_affinity(null_mut(), None, None);
        idris_rt_shard_shutdown(rt, None, null_mut());
        ACTIVE_ROOT.store(false, SeqCst);
        CLEANUPS.fetch_add(1, SeqCst);
        OrderedOutcome::ok(null_mut())
    }
}

// The owner reserves the complete result, including each scan's return
// record. The interval borrows these pointers to initialize the payload.
// A scalar returns in a register and requires no record.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_map(
    slot: *const *mut Domain,
    width: u32,
    family: u32,
    capture: *const u8,
    mut xs: *const u8,
    nil: *const u8,
    tail: usize,
    end: *mut u8,
    size: usize,
    link: usize,
    item: usize,
    record: usize,
    additional: u32,
) -> OrderedOutcome {
    unsafe {
        let shard = match primary(slot, width, 0) {
            Ok(s) => s,
            Err(err) => return err,
        };
        let slot_fits = |offset: usize| {
            offset >= 8 && offset.is_multiple_of(8) && offset <= size.saturating_sub(8)
        };
        require(size <= i64::MAX as usize && slot_fits(link));
        require(record == 0 || (record <= i64::MAX as usize && item != link && slot_fits(item)));
        let mut root = end;
        let mut next = &raw mut root;
        let mut pieces = Pieces::new();
        let mut allocs = 0u64;
        while xs != nil {
            let first = xs;
            let start = next;
            for _ in 0..=additional {
                let cell = idris_rt_cell(size as i64);
                allocs += 1;
                if record != 0 {
                    cell.add(item).cast::<*mut u8>().write(idris_rt_cell(record as i64));
                    allocs += 1;
                }
                next.write(cell);
                next = cell.add(link).cast();
                xs = xs.add(tail).cast::<*const u8>().read();
                if xs == nil {
                    break;
                }
            }
            pieces.push(Piece {
                capture, first, stop: xs, head: start.read(), family,
                completed: 0, executed_home: 0, worker_tid: 0,
            });
        }
        next.write(end);
        // All backing, including the finisher, exists before any claim.
        let count = pieces.len as u64;
        let base = pieces.base;
        let r = runner(Dispatch::Drained, Destination::List { pieces, root });
        PAID_ALLOCS.fetch_add(allocs + 1, SeqCst);
        ACCEPTED_CALLS.fetch_add(1, SeqCst);
        // Empty inputs have no leaf to claim. Every other batch goes
        // through the admitted domain, including a single piece.
        if count != 0 {
            let epoch = idris_rt_shard_submit_all(
                shard, count, family, base.expose_provenance() as u64, size_of::<Piece>() as u64,
            );
            (*r).dispatch = Dispatch::Submitted(shard, epoch);
        }
        OrderedOutcome::ok(r)
    }
}

// Returning to the pull loop publishes the just-filled piece. Waiting
// primary and worker shards use the same dispatcher and leaf code.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_next(r: *mut Runner) -> *mut Piece {
    unsafe {
        let Some(r) = r.as_mut() else { return null_mut() };
        let shard = match r.dispatch {
            Dispatch::Worker(h) | Dispatch::Submitted(h, _) => h,
            Dispatch::Drained => return null_mut(),
        };
        if r.token != 0 {
            let tid = current_tid();
            if !r.last_piece.is_null() {
                (*r.last_piece).completed = 1;
                (*r.last_piece).executed_home = (*shard).id;
                (*r.last_piece).worker_tid = tid;
                r.last_piece = null_mut();
            }
            HOMES_EXECUTED.fetch_add(1, SeqCst);
            record_tid(tid);
            require(idris_rt_shard_publish(shard, r.token, 0, 0));
            r.token = 0;
        }
        let mut job = MaybeUninit::uninit();
        if !idris_rt_shard_pull(shard, job.as_mut_ptr(), true) {
            if let Dispatch::Submitted(_, epoch) = r.dispatch {
                require(pull::idris_rt_shard_release(shard, epoch));
            }
            r.dispatch = Dispatch::Drained;
            return null_mut();
        }
        let job = job.assume_init();
        r.token = job.token;
        let piece: *mut Piece = ptr::with_exposed_provenance_mut(job.input as usize);
        r.last_piece = piece;
        piece
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_adopt(r: *mut Runner) -> *mut u8 {
    unsafe {
        let Destination::List { pieces, root } = take(r) else { libc::abort() };
        drop(pieces);
        idris_rt_release(r.cast());
        CLEANUPS.fetch_add(1, SeqCst);
        root
    }
}

// The primary keeps the domain here, and each worker its own dispatcher.
pub(super) struct Exchange {
    domain: Domain,
    runner: Runner,
}

unsafe fn exchange(shard: *mut Shard) -> *mut Exchange {
    unsafe { (*(*shard).rt).slot((*shard).id).service.get().cast() }
}

// Logical owner computations never enter this API. A physical request
// lends its register only to the exact non-transferable home.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_address(
    slot: *const *mut Domain,
    width: u32,
    family: u32,
    capture: *const u8,
    home: u32,
    value: u64,
) -> OrderedOutcome {
    unsafe {
        let shard = match primary(slot, width, home) {
            Ok(s) => s,
            Err(err) => return err,
        };
        let mut pieces = Pieces::new();
        pieces.push(Piece {
            capture, first: ptr::without_provenance(value as usize), stop: ptr::null(),
            head: null_mut(), family, completed: 0, executed_home: 0, worker_tid: 0,
        });
        let descriptor = super::Descriptor {
            token: 0, parent: 0, input: pieces.base.expose_provenance() as u64, output: 0,
            family, home, flags: super::pull::LOCAL, group: 0,
        };
        let epoch = super::idris_rt_shard_reserve(shard, 1, 0, 0);
        let r = runner(Dispatch::Submitted(shard, epoch), Destination::Register(pieces));
        PAID_ALLOCS.fetch_add(1, SeqCst);
        ACCEPTED_CALLS.fetch_add(1, SeqCst);
        require(super::idris_rt_shard_submit(shard, epoch, &descriptor) != 0);
        OrderedOutcome::ok(r)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_addressed_finish(r: *mut Runner) -> OrderedOutcome {
    unsafe {
        let Destination::Register(pieces) = take(r) else { libc::abort() };
        let piece = &*pieces.base;
        let completed = piece.completed != 0;
        let val = piece.head.addr() as u64;
        let executed_home = piece.executed_home;
        let worker_tid = piece.worker_tid;
        drop(pieces);
        idris_rt_release(r.cast());
        CLEANUPS.fetch_add(1, SeqCst);
        if !completed {
            return deny(OrderedStatus::Cancelled, "addressed job did not complete", 0);
        }
        OrderedOutcome::value(val, executed_home, worker_tid)
    }
}
