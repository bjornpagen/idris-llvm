// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! An explicit batch fixes the piece extent. The owner reserves output
//! links before publication and retains the input until all claims drain.

use super::{
    Hooks, Launch, Request, Shard, Start, admission, idris_rt_shard_attach,
    idris_rt_shard_primary, idris_rt_shard_publish, idris_rt_shard_pull,
    idris_rt_shard_ready, idris_rt_shard_shutdown, idris_rt_shard_submit_all, pull, require,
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

const OUTCOME_BASE: OrderedOutcome = OrderedOutcome {
    status: OrderedStatus::Ok as u32,
    errno: 0,
    value: 0,
    runner: null_mut(),
    executed_home: 0,
    worker_tid: 0,
    reason: ptr::null(),
    reason_len: 0,
};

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

struct AtomicCounters {
    homes_executed: AtomicU64,
    distinct_threads: AtomicU64,
    paid_allocs: AtomicU64,
    cleanups: AtomicU64,
    accepted_calls: AtomicU64,
    denied_calls: AtomicU64,
}

static ACTIVE_ROOT: AtomicBool = AtomicBool::new(false);
static CHECKED_STACK: AtomicU64 = AtomicU64::new(0);
static COUNTERS: AtomicCounters = AtomicCounters {
    homes_executed: AtomicU64::new(0),
    distinct_threads: AtomicU64::new(0),
    paid_allocs: AtomicU64::new(0),
    cleanups: AtomicU64::new(0),
    accepted_calls: AtomicU64::new(0),
    denied_calls: AtomicU64::new(0),
};
static SEEN_TIDS: [AtomicU64; 64] = [const { AtomicU64::new(0) }; 64];

fn current_tid() -> u64 {
    let raw = unsafe { libc::pthread_self() } as usize as u64;
    if raw == 0 { 1 } else { raw }
}

fn record_tid(tid: u64) {
    for slot in &SEEN_TIDS {
        let cur = slot.load(SeqCst);
        if cur == tid { return; }
        if cur == 0 {
            match slot.compare_exchange(0, tid, SeqCst, SeqCst) {
                Ok(_) => { COUNTERS.distinct_threads.fetch_add(1, SeqCst); return; }
                Err(existing) if existing == tid => return,
                Err(_) => continue,
            }
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_ordered_reset_counters() {
    for c in [&COUNTERS.homes_executed, &COUNTERS.distinct_threads, &COUNTERS.paid_allocs,
              &COUNTERS.cleanups, &COUNTERS.accepted_calls, &COUNTERS.denied_calls] {
        c.store(0, SeqCst);
    }
    for slot in &SEEN_TIDS { slot.store(0, SeqCst); }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_counters(out: *mut OrderedCounters) {
    if !out.is_null() {
        unsafe {
            out.write(OrderedCounters {
                homes_executed: COUNTERS.homes_executed.load(SeqCst),
                distinct_threads: COUNTERS.distinct_threads.load(SeqCst),
                paid_allocs: COUNTERS.paid_allocs.load(SeqCst),
                cleanups: COUNTERS.cleanups.load(SeqCst),
                accepted_calls: COUNTERS.accepted_calls.load(SeqCst),
                denied_calls: COUNTERS.denied_calls.load(SeqCst),
            });
        }
    }
}

#[cfg(target_os = "linux")]
unsafe extern "C" fn place<const INHERITED: bool>(raw: *mut c_void) -> i32 {
    unsafe { &*raw.cast::<super::Runtime>() }.lease.as_ref().map_or(0, |l| l.place(INHERITED))
}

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

struct Pieces {
    base: *mut Piece,
    len: usize,
    capacity: usize,
}

impl Pieces {
    fn push(&mut self, item: Piece) {
        if self.len == self.capacity {
            let limit = isize::MAX as usize / size_of::<Piece>();
            if self.len == limit { unsafe { idris_rt_out_of_memory() } }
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
        if !self.base.is_null() { unsafe { idris_rt_release(self.base.cast()) } }
    }
}

enum Dispatch {
    Worker(*mut Shard),
    Submitted(*mut Shard, u64),
    Drained,
}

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

unsafe fn take(r: *mut Runner) -> Destination {
    let Runner { dispatch: Dispatch::Drained, destination, .. } = (unsafe { r.read() })
        else { unsafe { libc::abort() } };
    destination
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_attach(arg: *mut c_void) -> *mut Runner {
    unsafe {
        let shard = idris_rt_shard_attach(arg);
        if shard.is_null() { return null_mut(); }
        let r = &raw mut (*exchange(shard)).runner;
        r.write(Runner {
            dispatch: Dispatch::Worker(shard),
            token: 0,
            last_piece: null_mut(),
            destination: Destination::Worker,
        });
        let attached = idris_rt_reactor_attach() == 0;
        if !idris_rt_shard_ready(shard, attached) {
            if attached { idris_rt_shard_detach(); }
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
    COUNTERS.denied_calls.fetch_add(1, SeqCst);
    OrderedOutcome { status: status as u32, errno, reason: reason.as_ptr(), reason_len: reason.len(), ..OUTCOME_BASE }
}

fn deny_open(status: OrderedStatus, reason: &str, errno: i32) -> OrderedOutcome {
    ACTIVE_ROOT.store(false, SeqCst);
    deny(status, reason, errno)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_open(
    slot: *mut *mut Domain, entry: Option<Start>, grant: u32, width: u32, greatest_home: u32,
) -> OrderedOutcome {
    unsafe {
        let Some(slot) = slot.as_mut() else {
            return deny(OrderedStatus::InvalidContract, "missing ordered domain slot", 0);
        };
        if !slot.is_null() || ACTIVE_ROOT.compare_exchange(false, true, SeqCst, SeqCst).is_err() {
            return deny(OrderedStatus::DuplicateRoot, "ordered domain already open", 0);
        }
        let Some(entry) = entry else {
            return deny_open(OrderedStatus::InvalidContract, "missing ordered worker entry", 0);
        };
        let bad = if width == 0 {
            "zero ordered width"
        } else if grant == 0 {
            "missing ordered domain grant"
        } else if width != grant {
            "ordered width differs from grant"
        } else if greatest_home >= width {
            "ordered home outside requested width"
        } else {
            ""
        };
        if !bad.is_empty() {
            return deny_open(OrderedStatus::WidthRefused, bad, 0);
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
        OUTCOME_BASE
    }
}

unsafe fn domain(slot: *const *mut Domain) -> Result<Domain, OrderedOutcome> {
    let Some(d) = (unsafe { slot.as_ref().and_then(|p| p.as_ref()) }) else {
        return Err(deny(OrderedStatus::InvalidContract, "ordered domain is not open", 0));
    };
    let rt = unsafe { d.owner.as_ref().rt };
    require(unsafe { idris_rt_shard_primary(rt) } == d.owner.as_ptr());
    if !unsafe { &*rt }.pool.0.lock().scope.closed() {
        return Err(deny(OrderedStatus::BusyDomain, "ordered domain is busy", 0));
    }
    Ok(*d)
}

unsafe fn primary(slot: *const *mut Domain, width: u32, home: u32) -> Result<*mut Shard, OrderedOutcome> {
    let d = unsafe { domain(slot)? };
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
        COUNTERS.cleanups.fetch_add(1, SeqCst);
        OUTCOME_BASE
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_map(
    slot: *const *mut Domain, width: u32, family: u32, capture: *const u8,
    mut xs: *const u8, nil: *const u8, tail: usize, end: *mut u8,
    size: usize, link: usize, item: usize, record: usize, additional: u32,
) -> OrderedOutcome {
    unsafe {
        let shard = match primary(slot, width, 0) { Ok(s) => s, Err(err) => return err };
        let slot_fits = |offset: usize| offset >= 8 && offset.is_multiple_of(8) && offset <= size.saturating_sub(8);
        require(size <= i64::MAX as usize && slot_fits(link));
        require(record == 0 || (record <= i64::MAX as usize && item != link && slot_fits(item)));
        let mut root = end;
        let mut next = &raw mut root;
        let mut pieces = Pieces { base: null_mut(), len: 0, capacity: 0 };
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
                if xs == nil { break; }
            }
            pieces.push(Piece {
                capture, first, stop: xs, head: start.read(), family,
                completed: 0, executed_home: 0, worker_tid: 0,
            });
        }
        next.write(end);
        let count = pieces.len as u64;
        let base = pieces.base;
        let r = runner(Dispatch::Drained, Destination::List { pieces, root });
        COUNTERS.paid_allocs.fetch_add(allocs + 1, SeqCst);
        COUNTERS.accepted_calls.fetch_add(1, SeqCst);
        if count != 0 {
            let epoch = idris_rt_shard_submit_all(
                shard, count, family, base.expose_provenance() as u64, size_of::<Piece>() as u64,
            );
            (*r).dispatch = Dispatch::Submitted(shard, epoch);
        }
        OrderedOutcome { runner: r, ..OUTCOME_BASE }
    }
}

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
            COUNTERS.homes_executed.fetch_add(1, SeqCst);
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
        COUNTERS.cleanups.fetch_add(1, SeqCst);
        root
    }
}

pub(super) struct Exchange {
    domain: Domain,
    runner: Runner,
}

unsafe fn exchange(shard: *mut Shard) -> *mut Exchange {
    unsafe { (*(*shard).rt).slot((*shard).id).service.get().cast() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_address(
    slot: *const *mut Domain, width: u32, family: u32, capture: *const u8, home: u32, value: u64,
) -> OrderedOutcome {
    unsafe {
        let shard = match primary(slot, width, home) { Ok(s) => s, Err(err) => return err };
        let mut pieces = Pieces { base: null_mut(), len: 0, capacity: 0 };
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
        COUNTERS.paid_allocs.fetch_add(1, SeqCst);
        COUNTERS.accepted_calls.fetch_add(1, SeqCst);
        require(super::idris_rt_shard_submit(shard, epoch, &descriptor) != 0);
        OrderedOutcome { runner: r, ..OUTCOME_BASE }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_addressed_finish(r: *mut Runner) -> OrderedOutcome {
    unsafe {
        let Destination::Register(pieces) = take(r) else { libc::abort() };
        let piece = &*pieces.base;
        let (completed, value, executed_home, worker_tid) =
            (piece.completed != 0, piece.head.addr() as u64, piece.executed_home, piece.worker_tid);
        drop(pieces);
        idris_rt_release(r.cast());
        COUNTERS.cleanups.fetch_add(1, SeqCst);
        if !completed {
            return deny(OrderedStatus::Cancelled, "addressed job did not complete", 0);
        }
        OrderedOutcome { value, executed_home, worker_tid, ..OUTCOME_BASE }
    }
}
