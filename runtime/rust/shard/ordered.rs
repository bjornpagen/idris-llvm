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
    Ok = 0, WidthRefused = 1, DuplicateRoot = 2, BusyDomain = 3,
    AttachFailed = 4, Cancelled = 5, InvalidContract = 6,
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
    status: OrderedStatus::Ok as u32, errno: 0, value: 0, runner: null_mut(),
    executed_home: 0, worker_tid: 0, reason: ptr::null(), reason_len: 0,
};

const HOMES: usize = 0;
const THREADS: usize = 1;
const ALLOCS: usize = 2;
const CLEANUPS: usize = 3;
const ACCEPTED: usize = 4;
const DENIED: usize = 5;

static ACTIVE_ROOT: AtomicBool = AtomicBool::new(false);
static COUNTERS: [AtomicU64; 6] = [const { AtomicU64::new(0) }; 6];
static SEEN_TIDS: [AtomicU64; 64] = [const { AtomicU64::new(0) }; 64];

fn bump(i: usize, n: u64) { COUNTERS[i].fetch_add(n, SeqCst); }
fn current_tid() -> u64 { (unsafe { libc::pthread_self() } as usize as u64).max(1) }

fn record_tid(tid: u64) {
    for slot in &SEEN_TIDS {
        let cur = slot.load(SeqCst);
        if cur == tid { return; }
        if cur == 0 {
            match slot.compare_exchange(0, tid, SeqCst, SeqCst) {
                Ok(_) => { bump(THREADS, 1); return; }
                Err(existing) if existing == tid => return,
                Err(_) => {}
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_counters(out: *mut [u64; 6]) {
    if !out.is_null() { unsafe { out.write(core::array::from_fn(|i| COUNTERS[i].load(SeqCst))); } }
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

struct Pieces { base: *mut Piece, len: usize, capacity: usize }

impl Pieces {
    fn new() -> Self { Self { base: null_mut(), len: 0, capacity: 0 } }
    fn push(&mut self, capture: *const u8, first: *const u8, stop: *const u8, head: *mut u8, family: u32) {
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
        unsafe {
            self.base.add(self.len).write(Piece {
                capture, first, stop, head, family, completed: 0, executed_home: 0, worker_tid: 0,
            });
        }
        self.len += 1;
    }
}

impl Drop for Pieces {
    fn drop(&mut self) { if !self.base.is_null() { unsafe { idris_rt_release(self.base.cast()) } } }
}

enum Dispatch { Worker(*mut Shard), Submitted(*mut Shard, u64), Drained }
enum Destination { Worker, Register(Pieces), List { _pieces: Pieces, root: *mut u8 } }

pub struct Runner {
    dispatch: Dispatch,
    token: u64,
    last_piece: *mut Piece,
    destination: Destination,
}

unsafe fn take(r: *mut Runner) -> Destination {
    let Runner { dispatch: Dispatch::Drained, destination, .. } = (unsafe { r.read() }) else { unsafe { libc::abort() } };
    destination
}

unsafe fn finish_runner(r: *mut Runner) -> Destination {
    let dest = unsafe { take(r) };
    unsafe { idris_rt_release(r.cast()) };
    bump(CLEANUPS, 1);
    dest
}

unsafe fn submit_runner(dispatch: Dispatch, destination: Destination, allocs: u64) -> OrderedOutcome {
    let r = unsafe {
        let r = idris_rt_allocate(size_of::<Runner>()).cast::<Runner>();
        r.write(Runner { dispatch, token: 0, last_piece: null_mut(), destination });
        r
    };
    bump(ALLOCS, allocs);
    bump(ACCEPTED, 1);
    OrderedOutcome { runner: r, ..OUTCOME_BASE }
}

pub(super) unsafe fn attach_ready(handle: *mut Shard, ok: bool) -> bool {
    unsafe {
        let attached = ok && idris_rt_reactor_attach() == 0;
        if idris_rt_shard_ready(handle, attached) { return true; }
        if attached { idris_rt_shard_detach(); }
        false
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_attach(arg: *mut c_void) -> *mut Runner {
    unsafe {
        let shard = idris_rt_shard_attach(arg);
        if shard.is_null() { return null_mut(); }
        let r = &raw mut (*exchange(shard)).runner;
        r.write(Runner { dispatch: Dispatch::Worker(shard), token: 0, last_piece: null_mut(), destination: Destination::Worker });
        if attach_ready(shard, true) { r } else { null_mut() }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_leave(r: *mut Runner) {
    if !r.is_null() { unsafe { let Destination::Worker = take(r) else { libc::abort() }; idris_rt_shard_detach(); } }
}

#[derive(Clone, Copy)]
pub struct Domain { owner: NonNull<Shard>, greatest_home: u32 }

fn deny(status: OrderedStatus, reason: &str, errno: i32) -> OrderedOutcome {
    bump(DENIED, 1);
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
        let Some(slot) = slot.as_mut() else { return deny(OrderedStatus::InvalidContract, "missing ordered domain slot", 0); };
        if !slot.is_null() || ACTIVE_ROOT.compare_exchange(false, true, SeqCst, SeqCst).is_err() {
            return deny(OrderedStatus::DuplicateRoot, "ordered domain already open", 0);
        }
        let Some(entry) = entry else { return deny_open(OrderedStatus::InvalidContract, "missing ordered worker entry", 0); };
        let bad = if width == 0 { "zero ordered width" }
            else if grant == 0 { "missing ordered domain grant" }
            else if width != grant { "ordered width differs from grant" }
            else if greatest_home >= width { "ordered home outside requested width" }
            else { "" };
        if !bad.is_empty() { return deny_open(OrderedStatus::WidthRefused, bad, 0); }
        if idris_rt_domain_stack() == 0 { return deny_open(OrderedStatus::InvalidContract, "missing ordered worker stack bound", 0); }
        let request = Request { workers: width, minimum: width, ..Request::default() };
        let hooks = Hooks { stack_bytes: Some(idris_rt_domain_stack), scratch_bytes: super::DEFAULT_SCRATCH, ..Hooks::default() };
        let (rt, _) = match admission::start(request, hooks, Launch::Native(entry)) {
            Ok(pair) => pair,
            Err(a) => {
                if a.refusal == 6 || a.error == libc::ENOMEM { ACTIVE_ROOT.store(false, SeqCst); idris_rt_out_of_memory(); }
                let st = if (2..=5).contains(&a.refusal) { OrderedStatus::WidthRefused } else { OrderedStatus::AttachFailed };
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
    if width != unsafe { d.owner.as_ref().count } { return Err(deny(OrderedStatus::WidthRefused, "ordered call width differs from grant", 0)); }
    if home > d.greatest_home { return Err(deny(OrderedStatus::WidthRefused, "ordered home outside admitted range", 0)); }
    Ok(d.owner.as_ptr())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_close(slot: *mut *mut Domain) -> OrderedOutcome {
    unsafe {
        let rt = match domain(slot) { Ok(d) => d.owner.as_ref().rt, Err(err) => return err };
        slot.write(null_mut());
        #[cfg(target_os = "linux")]
        idris_rt_domain_affinity(null_mut(), None, None);
        idris_rt_shard_shutdown(rt, None, null_mut());
        ACTIVE_ROOT.store(false, SeqCst);
        bump(CLEANUPS, 1);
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
        let (mut root, mut pieces, mut allocs) = (end, Pieces::new(), 0u64);
        let mut next = &raw mut root;
        while xs != nil {
            let (first, start) = (xs, next);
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
            pieces.push(capture, first, xs, start.read(), family);
        }
        next.write(end);
        let dispatch = if pieces.len == 0 {
            Dispatch::Drained
        } else {
            let epoch = idris_rt_shard_submit_all(
                shard, pieces.len as u64, family, pieces.base.expose_provenance() as u64, size_of::<Piece>() as u64,
            );
            Dispatch::Submitted(shard, epoch)
        };
        submit_runner(dispatch, Destination::List { _pieces: pieces, root }, allocs + 1)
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
                ((*r.last_piece).completed, (*r.last_piece).executed_home, (*r.last_piece).worker_tid) = (1, (*shard).id, tid);
                r.last_piece = null_mut();
            }
            bump(HOMES, 1);
            record_tid(tid);
            require(idris_rt_shard_publish(shard, r.token, 0, 0));
            r.token = 0;
        }
        let mut job = MaybeUninit::uninit();
        if !idris_rt_shard_pull(shard, job.as_mut_ptr(), true) {
            if let Dispatch::Submitted(_, epoch) = r.dispatch { require(pull::idris_rt_shard_release(shard, epoch)); }
            r.dispatch = Dispatch::Drained;
            return null_mut();
        }
        let job = job.assume_init();
        r.token = job.token;
        r.last_piece = ptr::with_exposed_provenance_mut(job.input as usize);
        r.last_piece
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_adopt(r: *mut Runner) -> *mut u8 {
    unsafe {
        let Destination::List { root, .. } = finish_runner(r) else { libc::abort() };
        root
    }
}

pub(super) struct Exchange { domain: Domain, runner: Runner }

unsafe fn exchange(shard: *mut Shard) -> *mut Exchange {
    unsafe { (*(*shard).rt).slot((*shard).id).service.get().cast() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_address(
    slot: *const *mut Domain, width: u32, family: u32, capture: *const u8, home: u32, value: u64,
) -> OrderedOutcome {
    unsafe {
        let shard = match primary(slot, width, home) { Ok(s) => s, Err(err) => return err };
        let mut pieces = Pieces::new();
        pieces.push(capture, ptr::without_provenance(value as usize), ptr::null(), null_mut(), family);
        let descriptor = super::Descriptor {
            token: 0, parent: 0, input: pieces.base.expose_provenance() as u64, output: 0,
            family, home, flags: super::pull::LOCAL, group: 0,
        };
        let epoch = super::idris_rt_shard_reserve(shard, 1, 0, 0);
        require(super::idris_rt_shard_submit(shard, epoch, &descriptor) != 0);
        submit_runner(Dispatch::Submitted(shard, epoch), Destination::Register(pieces), 1)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_addressed_finish(r: *mut Runner) -> OrderedOutcome {
    unsafe {
        let Destination::Register(pieces) = finish_runner(r) else { libc::abort() };
        let p = &*pieces.base;
        let out = if p.completed == 0 {
            deny(OrderedStatus::Cancelled, "addressed job did not complete", 0)
        } else {
            OrderedOutcome { value: p.head.addr() as u64, executed_home: p.executed_home, worker_tid: p.worker_tid, ..OUTCOME_BASE }
        };
        drop(pieces);
        out
    }
}
