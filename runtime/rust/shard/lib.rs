// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Persistent worker pool and bounded, ownership-transferring mailboxes.
//! The worker pool links as one archive member. Only live pools need a pthread key.
//!
//! Handles belong to the current callback. The caller owns the context and
//! keeps it alive through dispatch. A thread creator must obey pthread_create's
//! success and failure contract and return joinable threads. Before shutdown,
//! stop initiating calls on the runtime. Shutdown waits for admitted callbacks
//! and senders, and must itself run outside those callbacks.
#![no_std]

use core::{
    cell::{Cell, UnsafeCell},
    ffi::c_void,
    mem::{MaybeUninit, align_of, size_of},
    ops::{Deref, DerefMut},
    ptr::{null, null_mut},
    sync::atomic::{
        AtomicBool, AtomicU32, AtomicU64,
        Ordering::{self, Acquire, Relaxed, Release, SeqCst},
    },
};
use libc::{pthread_attr_t, pthread_cond_t, pthread_key_t, pthread_mutex_t, pthread_t};

mod admission;
mod batch;
mod hosted;
mod ordered;
mod pull;
mod rows;
mod scope;
#[cfg(target_os = "linux")]
mod topology;
pub use admission::*;
pub use hosted::*;
pub use pull::*;
pub use scope::{Chunk, Pool};

const CAP: usize = 256;
const DEFAULT_SCRATCH: usize = 64 * 1024;
const _: () = assert!(usize::BITS == 64 && CAP.is_power_of_two() && size_of::<Message>() == 32);

#[repr(align(128))]
struct Line<T>(T);

type Job = unsafe extern "C" fn(*mut Shard, *mut c_void);
type RangeJob = unsafe extern "C" fn(*mut Shard, u64, u64, *mut c_void);
type Dispose = unsafe extern "C" fn(*mut Message, *mut c_void);
type Start = extern "C" fn(*mut c_void) -> *mut c_void;
#[derive(Clone, Copy)]
enum Launch {
    Batch,
    Native(Start),
    Hosted,
}
type Spawn = unsafe extern "C" fn(
    *mut pthread_t,
    *const pthread_attr_t,
    Start,
    *mut c_void,
) -> libc::c_int;

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Hooks {
    start_thread: Option<unsafe extern "C" fn()>,
    stack_bytes: Option<unsafe extern "C" fn() -> u64>,
    scratch_bytes: usize,
    create_thread: Option<Spawn>,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Message {
    tag: u64,
    word0: u64,
    word1: u64,
    src_shard: u32,
    flags: u32,
}

#[repr(C)]
#[derive(Default)]
pub struct Stats {
    worker_starts: u64,
    dispatches: u64,
    scratch_allocs: u64,
    scratch_peak_bytes: u64,
    shutdowns: u64,
    messages_sent: u64,
    messages_rejected: u64,
    messages_destroyed_on_shutdown: u64,
}

#[repr(C)]
pub struct Shard {
    id: u32,
    count: u32,
    rt: *mut Runtime,
    local: *mut c_void,
    scratch_base: *mut u8,
    scratch_cap: usize,
    scratch_used: usize,
}

// Operating on an initialized primitive must succeed. Startup failures instead
// release every initialized primitive and return null from open.
#[inline(always)]
fn require(ok: bool) {
    if !ok {
        unsafe { libc::abort() }
    }
}

struct Signal(UnsafeCell<pthread_cond_t>);

impl Signal {
    fn init(&self) -> bool {
        unsafe { libc::pthread_cond_init(self.0.get(), null()) == 0 }
    }
    fn destroy(&self) {
        require(unsafe { libc::pthread_cond_destroy(self.0.get()) } == 0)
    }
    fn one(&self) {
        require(unsafe { libc::pthread_cond_signal(self.0.get()) } == 0)
    }
    fn all(&self) {
        require(unsafe { libc::pthread_cond_broadcast(self.0.get()) } == 0)
    }
}

struct Gate<T> {
    mutex: UnsafeCell<pthread_mutex_t>,
    changed: Signal,
    state: UnsafeCell<T>,
}

struct Guard<'a, T>(&'a Gate<T>);

impl<T> Gate<T> {
    fn init(&self) -> bool {
        if unsafe { libc::pthread_mutex_init(self.mutex.get(), null()) } != 0 {
            return false;
        }
        if self.changed.init() {
            return true;
        }
        unsafe {
            libc::pthread_mutex_destroy(self.mutex.get());
        }
        false
    }
    fn destroy(&self) {
        self.changed.destroy();
        require(unsafe { libc::pthread_mutex_destroy(self.mutex.get()) } == 0);
    }
    fn lock(&self) -> Guard<'_, T> {
        require(unsafe { libc::pthread_mutex_lock(self.mutex.get()) } == 0);
        Guard(self)
    }
}

impl<T> Guard<'_, T> {
    fn wait(&mut self, signal: &Signal) {
        require(unsafe { libc::pthread_cond_wait(signal.0.get(), self.0.mutex.get()) } == 0);
    }
}

impl<T> Deref for Guard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.0.state.get() }
    }
}
impl<T> DerefMut for Guard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.0.state.get() }
    }
}
impl<T> Drop for Guard<'_, T> {
    fn drop(&mut self) {
        require(unsafe { libc::pthread_mutex_unlock(self.0.mutex.get()) } == 0);
    }
}

struct Entry {
    seq: AtomicU64,
    msg: UnsafeCell<Message>,
}

struct Inbox {
    tail: Line<AtomicU64>,
    head: Line<Cell<u64>>,
    waiting: Line<AtomicBool>,
    wake: Gate<()>,
    cells: Line<[Entry; CAP]>,
}

impl Inbox {
    fn notify(&self) {
        let _lock = self.wake.lock();
        self.wake.changed.all();
    }
    fn push(&self, rt: &Runtime, msg: Message) -> bool {
        let mut pos = self.tail.0.load(Relaxed);
        loop {
            if rt.closed(Acquire) {
                return false;
            }
            let entry = &self.cells.0[pos as usize & (CAP - 1)];
            let diff = entry.seq.load(Acquire).wrapping_sub(pos) as i64;
            if diff < 0 {
                return false;
            }
            if diff > 0 {
                pos = self.tail.0.load(Relaxed);
                continue;
            }
            let next = pos.wrapping_add(1);
            if let Err(actual) = self.tail.0.compare_exchange_weak(pos, next, Relaxed, Relaxed) {
                pos = actual;
                continue;
            }
            // Winning the reservation gives this producer exclusive write access.
            // Pair the ordered publication and waiter read with pop_wait's recheck.
            unsafe {
                entry.msg.get().write(msg);
            }
            entry.seq.store(next, SeqCst);
            if self.waiting.0.load(SeqCst) {
                let _lock = self.wake.lock();
                self.wake.changed.one();
            }
            return true;
        }
    }
    // One consumer owns head. Shutdown takes over only after joins and publication.
    fn pop(&self, order: Ordering) -> Option<Message> {
        let pos = self.head.0.get();
        let entry = &self.cells.0[pos as usize & (CAP - 1)];
        if entry.seq.load(order) != pos.wrapping_add(1) {
            return None;
        }
        let msg = unsafe { entry.msg.get().read() };
        entry.seq.store(pos.wrapping_add(CAP as u64), Release);
        self.head.0.set(pos.wrapping_add(1));
        Some(msg)
    }
    fn pop_wait(&self, rt: &Runtime) -> Option<Message> {
        if rt.closed(Acquire) {
            return None;
        }
        if let Some(msg) = self.pop(Acquire) {
            return Some(msg);
        }
        let mut guard = self.wake.lock();
        self.waiting.0.store(true, SeqCst);
        let result = loop {
            if rt.closed(SeqCst) {
                break None;
            }
            if let Some(msg) = self.pop(SeqCst) {
                break Some(msg);
            }
            guard.wait(&self.wake.changed);
        };
        self.waiting.0.store(false, Relaxed);
        result
    }
}

struct Counters {
    allocs: AtomicU64,
    peak: AtomicU64,
    sent: AtomicU64,
    rejected: AtomicU64,
}

#[repr(align(128))]
struct Slot {
    handle: UnsafeCell<Shard>,
    service: UnsafeCell<MaybeUninit<ordered::Exchange>>,
    thread: UnsafeCell<pthread_t>,
    attached: UnsafeCell<bool>,
    #[cfg(target_os = "linux")]
    cpu: u32,
    counters: Counters,
    locality: batch::Locality,
    cursor: Line<AtomicU64>,
    queues: UnsafeCell<pull::Queues>,
    claims: UnsafeCell<pull::Claims>,
    parked: UnsafeCell<pull::Parked>,
    runnable: Signal,
    inbox: Inbox,
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum Work {
    Idle,
    Whole(Job, *mut c_void),
    Range(RangeJob, u64, *mut c_void),
    Rows(u64, *const rows::Call),
    Jobs(RangeJob, u64, *mut c_void),
}

impl Work {
    // The handle can be modified by the callback. Keep no Rust reference alive.
    fn invoke(self, handle: *mut Shard) {
        unsafe {
            match self {
                Self::Idle => libc::abort(),
                Self::Whole(job, ctx) => job(handle, ctx),
                Self::Range(job, total, ctx) => {
                    let range = batch::interval(total, (*handle).id, (*handle).count);
                    job(handle, range.start, range.end, ctx);
                }
                Self::Rows(total, call) => {
                    let range = batch::interval(total, (*handle).id, (*handle).count);
                    (*call).run(range.start as i64, range.end as i64);
                }
                Self::Jobs(job, total, ctx) => {
                    let rt = &*(*handle).rt;
                    rt.jobs(total, (*handle).id, |range| job(handle, range.start, range.end, ctx));
                }
            }
        }
    }
}

#[repr(u8)]
#[derive(PartialEq, Eq)]
enum Life {
    Starting,
    Initializing,
    Running,
    Aborting,
    ShuttingDown,
}

struct Dispatch {
    life: Life,
    work: Work,
    generation: u64,
    active: bool,
    inline: u32,
    ready: u32,
    pending: u32,
    scope: pull::Scope,
}

struct Barrier {
    arrived: u32,
    epoch: u64,
}

pub struct Runtime {
    count: u32,
    launch: Launch,
    context: Context,
    mapped: usize,
    hooks: Hooks,
    slots: *mut Slot,
    words: *mut Line<AtomicU64>,
    local_scope: *mut u8,
    #[cfg(target_os = "linux")]
    lease: Option<topology::Lease>,
    cancelled: Line<AtomicBool>,
    shutting_down: AtomicBool,
    senders: AtomicU32,
    single_calls: AtomicU32,
    dispatches: Line<AtomicU64>,
    starts: AtomicU64,
    external: Counters,
    pool: Line<Gate<Dispatch>>,
    done: Signal,
    idle: Signal,
    barrier: Line<Gate<Barrier>>,
}

impl Runtime {
    fn slot(&self, i: u32) -> &Slot {
        require(i < self.count);
        unsafe { &*self.slots.add(i as usize) }
    }
    fn closed(&self, order: Ordering) -> bool {
        self.shutting_down.load(order) || self.cancelled.0.load(order)
    }
    fn wake_all(&self) {
        for i in 0..self.count {
            self.slot(i).inbox.notify();
        }
    }
    fn stats(&self) -> Stats {
        let mut result = Stats {
            worker_starts: self.starts.load(Acquire),
            dispatches: self.dispatches.0.load(Acquire),
            ..Stats::default()
        };
        let mut add = |c: &Counters| {
            result.scratch_allocs += c.allocs.load(Acquire);
            result.scratch_peak_bytes = result.scratch_peak_bytes.max(c.peak.load(Acquire));
            result.messages_sent += c.sent.load(Acquire);
            result.messages_rejected += c.rejected.load(Acquire);
        };
        add(&self.external);
        for i in 0..self.count {
            add(&self.slot(i).counters);
        }
        result
    }
}

struct Active {
    handle: *mut Shard,
    owner: *const Slot,
    outer: *const Active,
}

// All pools on one thread see the same callback chain, even when an
// ancestor belongs to another pool. The lock is taken only during pool
// construction and destruction. No thread destructor owns a frame.
struct Context(pthread_key_t);
static mut KEY_LOCK: pthread_mutex_t = libc::PTHREAD_MUTEX_INITIALIZER;
static mut LIVE_POOLS: usize = 0;
static mut KEY: pthread_key_t = 0;

impl Context {
    fn acquire() -> Option<Self> {
        unsafe {
            require(libc::pthread_mutex_lock(&raw mut KEY_LOCK) == 0);
            let context = if LIVE_POOLS != 0 || libc::pthread_key_create(&raw mut KEY, None) == 0 {
                LIVE_POOLS += 1;
                Some(Self(KEY))
            } else {
                None
            };
            require(libc::pthread_mutex_unlock(&raw mut KEY_LOCK) == 0);
            context
        }
    }

    fn release(&self) {
        unsafe {
            require(libc::pthread_mutex_lock(&raw mut KEY_LOCK) == 0);
            LIVE_POOLS -= 1;
            if LIVE_POOLS == 0 {
                require(libc::pthread_key_delete(self.0) == 0);
            }
            require(libc::pthread_mutex_unlock(&raw mut KEY_LOCK) == 0);
        }
    }

    #[inline]
    fn current(&self) -> *const Active {
        unsafe { libc::pthread_getspecific(self.0).cast() }
    }

    // Every callback runs synchronously at a non-unwinding ABI boundary.
    // Restore the borrowed predecessor before this local frame goes away.
    fn run(&self, handle: *mut Shard, owner: *const Slot, outer: *const Active, work: Work) {
        let frame = Active { handle, owner, outer };
        unsafe {
            require(libc::pthread_setspecific(self.0, (&raw const frame).cast()) == 0);
            work.invoke(handle);
            require(libc::pthread_setspecific(self.0, outer.cast()) == 0);
        }
    }
}

// A callback may synchronously dispatch another pool. Waiting for any
// ancestor from inside that callback would also wait for the caller itself.
fn inside(rt: &Runtime) -> bool {
    let mut cursor = rt.context.current();
    while let Some(frame) = unsafe { cursor.as_ref() } {
        if core::ptr::eq(unsafe { (*frame.handle).rt }, rt) {
            return true;
        }
        cursor = frame.outer;
    }
    false
}

fn owner(rt: &Runtime) -> Option<*const Slot> {
    let frame = unsafe { rt.context.current().as_ref() }?;
    let slot = frame.owner;
    if !slot.is_null() && core::ptr::eq(unsafe { (*(*slot).handle.get()).rt }, rt) {
        Some(slot)
    } else {
        None
    }
}

fn resolve(handle: *mut Shard, rt: &Runtime) -> Option<*const Slot> {
    let id = unsafe { (*handle).id };
    if id < rt.count {
        let slot = rt.slot(id);
        if handle == slot.handle.get() {
            return Some(slot);
        }
    }
    owner(rt)
}

fn run_inline(rt: *mut Runtime, outer: *const Active, base: *mut u8, cap: usize, work: Work) {
    let mut child = Shard {
        id: 0,
        count: 1,
        rt,
        local: null_mut(),
        scratch_base: base,
        scratch_cap: cap,
        scratch_used: 0,
    };
    let owner = unsafe { outer.as_ref() }.map_or(null(), |frame| frame.owner);
    unsafe { (*rt).context.run(&raw mut child, owner, outer, work) };
}

fn nested(rt: *mut Runtime, outer: &Active, work: Work) {
    unsafe {
        let parent = outer.handle;
        let used = (*parent).scratch_used;
        let cap = (*parent).scratch_cap;
        let base = (*parent).scratch_base;
        if !base.is_null() && used <= cap {
            run_inline(rt, outer, base.add(used), cap - used, work);
        } else {
            run_inline(rt, outer, null_mut(), 0, work);
        }
    }
}

#[inline(never)]
fn external(rt: *mut Runtime, work: Work) {
    let mut scratch = Line(MaybeUninit::<[u8; 4096]>::uninit());
    run_inline(rt, null(), scratch.0.as_mut_ptr().cast(), 4096, work);
}

fn increment(count: &AtomicU64, single_writer: bool) {
    if single_writer {
        count.store(count.load(Relaxed).wrapping_add(1), Relaxed);
    } else {
        count.fetch_add(1, Relaxed);
    }
}

fn dispatch(raw: *mut Runtime, work: Work) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else {
        return false;
    };
    require(matches!(rt.launch, Launch::Batch));
    // A prepared row call requires the admitted partition, even under contention.
    let exclusive = matches!(work, Work::Rows(..));
    let outer = rt.context.current();
    let parent = unsafe { outer.as_ref() };
    if let Some(frame) = parent.filter(|frame| unsafe { (*frame.handle).rt == raw }) {
        if exclusive { return false; }
        rt.dispatches.0.fetch_add(1, Relaxed);
        nested(raw, frame, work);
        return true;
    }
    if rt.count == 1 {
        // Only the first caller owns slot zero. A simultaneous caller needs
        // private scratch, and shutdown must wake a parked single receiver.
        let first = rt.single_calls.fetch_add(1, SeqCst) == 0;
        let run = (first || !exclusive) && !rt.shutting_down.load(SeqCst);
        if run {
            rt.dispatches.0.fetch_add(1, Relaxed);
            if first {
                let slot = rt.slot(0);
                rt.context.run(slot.handle.get(), slot, outer, work);
            } else if let Some(frame) = parent {
                nested(raw, frame, work);
            } else {
                external(raw, work);
            }
        }
        rt.single_calls.fetch_sub(1, Release);
        return run;
    }
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    if state.life != Life::Running || (exclusive && (state.active || state.inline != 0)) {
        return false;
    }
    rt.dispatches.0.fetch_add(1, Relaxed);
    if state.active {
        state.inline += 1;
        drop(state);
        if let Some(frame) = parent {
            nested(raw, frame, work);
        } else {
            external(raw, work);
        }
        let mut state = pool.lock();
        require(state.inline > 0);
        state.inline -= 1;
        if state.inline == 0 && !state.active {
            rt.idle.all();
        }
        return true;
    }
    state.active = true;
    state.work = work;
    state.pending = rt.count - 1;
    state.generation = state.generation.wrapping_add(1);
    pool.changed.all();
    drop(state);
    let slot = rt.slot(0);
    rt.context.run(slot.handle.get(), slot, outer, work);
    let mut state = pool.lock();
    while state.pending != 0 {
        state.wait(&rt.done);
    }
    state.work = Work::Idle;
    state.active = false;
    if state.inline == 0 {
        rt.idle.all();
    }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_attach(arg: *mut c_void) -> *mut Shard {
    let slot = unsafe { &*arg.cast::<Slot>() };
    let rt = unsafe { &*(*slot.handle.get()).rt };
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    while state.life == Life::Starting {
        state.wait(&pool.changed);
    }
    if state.life != Life::Initializing {
        return null_mut();
    }
    drop(state);
    if let Some(start) = rt.hooks.start_thread {
        unsafe {
            start();
        }
    }
    slot.handle.get()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_ready(handle: *mut Shard, ok: bool) -> bool {
    let rt = unsafe { &*(*handle).rt };
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    if state.life == Life::Initializing {
        if ok {
            rt.starts.fetch_add(1, Relaxed);
            state.ready += 1;
            if state.ready == rt.count - 1 {
                rt.done.one();
            }
        } else {
            state.life = Life::Aborting;
            rt.done.one();
            pool.changed.all();
        }
    }
    while state.life == Life::Initializing {
        state.wait(&pool.changed);
    }
    // A concurrently closing pool can still have an admitted dispatch.
    // Only an aborted start means this thread never joined the generation.
    state.life == Life::Running || (state.life == Life::ShuttingDown && state.ready == rt.count - 1)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_primary(raw: *mut Runtime) -> *mut Shard {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return null_mut() };
    if !matches!(rt.launch, Launch::Batch) && rt.slot(0).here() {
        rt.slot(0).handle.get()
    } else {
        null_mut()
    }
}

impl Slot {
    fn here(&self) -> bool {
        unsafe { libc::pthread_equal(*self.thread.get(), libc::pthread_self()) != 0 }
    }
}

extern "C" fn worker(arg: *mut c_void) -> *mut c_void {
    let handle = unsafe { idris_rt_shard_attach(arg) };
    if handle.is_null() || !unsafe { idris_rt_shard_ready(handle, true) } {
        return null_mut();
    }
    let slot = unsafe { &*arg.cast::<Slot>() };
    let rt = unsafe { &*(*handle).rt };
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    let mut seen = 0;
    loop {
        while state.generation == seen && state.life == Life::Running {
            state.wait(&pool.changed);
        }
        if state.generation == seen {
            return null_mut();
        }
        seen = state.generation;
        let work = state.work;
        drop(state);
        rt.context.run(slot.handle.get(), slot, null(), work);
        state = pool.lock();
        state.pending -= 1;
        if state.pending == 0 {
            rt.done.one();
        }
    }
}

fn align_up(n: usize, alignment: usize) -> Option<usize> {
    let mask = alignment - 1;
    Some(n.checked_add(mask)? & !mask)
}

// Admission owns a mapping until every reader has left its scope. Anonymous
// storage leaves the first page touch to the shard that actually uses it.
struct Mapping {
    base: core::ptr::NonNull<u8>,
    bytes: usize,
}

impl Mapping {
    fn new(bytes: usize) -> Option<Self> {
        if bytes == 0 || bytes > isize::MAX as usize {
            return None;
        }
        unsafe {
            let mem = libc::mmap(null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0);
            if mem == libc::MAP_FAILED {
                return None;
            }
            let Some(base) = core::ptr::NonNull::new(mem.cast()) else {
                libc::munmap(mem, bytes);
                return None;
            };
            Some(Self { base, bytes })
        }
    }
}

impl Drop for Mapping {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.base.as_ptr().cast(), self.bytes); }
    }
}

impl Runtime {
    fn init(&self) -> bool {
        if !self.pool.0.init() {
            return false;
        }
        if self.done.init() {
            if self.idle.init() {
                if self.barrier.0.init() {
                    for i in 0..self.count {
                        let slot = self.slot(i);
                        if !slot.inbox.wake.init() {
                            self.destroy(i);
                            return false;
                        }
                        if !matches!(self.launch, Launch::Batch) && !slot.runnable.init() {
                            slot.inbox.wake.destroy();
                            self.destroy(i);
                            return false;
                        }
                    }
                    return true;
                }
                self.idle.destroy();
            }
            self.done.destroy();
        }
        self.pool.0.destroy();
        false
    }
    fn destroy(&self, initialized: u32) {
        for i in 0..initialized {
            if !matches!(self.launch, Launch::Batch) {
                self.slot(i).runnable.destroy();
            }
            self.slot(i).inbox.wake.destroy();
        }
        self.barrier.0.destroy();
        self.idle.destroy();
        self.done.destroy();
        self.pool.0.destroy();
    }
    fn join(&self, spawned: u32) {
        for i in 1..=spawned {
            let thread = unsafe { *self.slot(i).thread.get() };
            require(unsafe { libc::pthread_join(thread, null_mut()) } == 0);
        }
    }
    fn start(&self, page: usize, plan: &mut admission::Plan) -> bool {
        if self.count == 1 {
            return true;
        }
        let entry = match self.launch {
            Launch::Batch => worker,
            Launch::Native(entry) => entry,
            Launch::Hosted => {
                // The managed VM creates and joins its own threads. Hand
                // the host an unpublished domain until all have attached.
                self.pool.0.lock().life = Life::Initializing;
                return true;
            }
        };
        let mut attrs = MaybeUninit::<pthread_attr_t>::uninit();
        let attr = attrs.as_mut_ptr();
        if unsafe { libc::pthread_attr_init(attr) } != 0 {
            return false;
        }
        // Reject an unsatisfied explicit stack contract before releasing any worker.
        if let Some(stack_bytes) = self.hooks.stack_bytes {
            let requested = unsafe { stack_bytes() } as usize;
            if requested != 0 {
                let size = align_up(requested.max(libc::PTHREAD_STACK_MIN), page);
                if !size.is_some_and(|n| unsafe { libc::pthread_attr_setstacksize(attr, n) == 0 }) {
                    plan.fail(7, libc::EINVAL);
                    unsafe {
                        libc::pthread_attr_destroy(attr);
                    }
                    return false;
                }
            }
        }
        if self.count > 1 {
            unsafe extern "C" {
                fn idris_rt_enter_multi();
            }
            unsafe { idris_rt_enter_multi() };
        }
        let spawn = self.hooks.create_thread.unwrap_or(libc::pthread_create);
        let mut spawned = 0;
        for i in 1..self.count {
            let slot = self.slot(i);
            let arg = (slot as *const Slot).cast_mut().cast();
            #[cfg(target_os = "linux")]
            if let Some(p) = &mut plan.placement {
                if let Err(err) = p.bind(i, attr) {
                    plan.fail(8, err);
                    break;
                }
            }
            let err = unsafe { spawn(slot.thread.get(), attr, entry, arg) };
            if err != 0 {
                plan.fail(9, err);
                break;
            }
            spawned += 1;
        }
        require(unsafe { libc::pthread_attr_destroy(attr) } == 0);
        let mut state = self.pool.0.lock();
        if spawned != self.count - 1 {
            state.life = Life::Aborting;
            self.pool.0.changed.all();
            drop(state);
            self.join(spawned);
            return false;
        }
        state.life = Life::Initializing;
        self.pool.0.changed.all();
        if !self.commit(state) {
            self.join(spawned);
            plan.fail(10, 0);
            return false;
        }
        true
    }

    fn commit(&self, mut state: Guard<'_, Dispatch>) -> bool {
        let spawned = self.count - 1;
        while state.life == Life::Initializing && state.ready < spawned {
            state.wait(&self.done);
        }
        if state.life != Life::Initializing {
            return false;
        }
        state.life = Life::Running;
        self.pool.0.changed.all();
        true
    }
}

fn open(plan: &mut admission::Plan, mut hooks: Hooks, launch: Launch) -> Option<*mut Runtime> {
    let count = plan.count.get();
    let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).ok()?;
    if !page.is_power_of_two() || page < align_of::<Runtime>() {
        return None;
    }
    if hooks.scratch_bytes == 0 {
        hooks.scratch_bytes = DEFAULT_SCRATCH;
    }
    let stride = align_up(hooks.scratch_bytes, align_of::<Slot>())?;
    let slots = size_of::<Slot>().checked_mul(count as usize)?;
    let words = (count as usize).div_ceil(64);
    let bitmap = size_of::<Line<AtomicU64>>().checked_mul(words)?;
    let scratch = stride.checked_mul(count as usize)?;
    let local_scope = if matches!(launch, Launch::Batch) { 0 } else {
        align_up(pull::scope_bytes(count), align_of::<Slot>())?
    };
    let bytes = size_of::<Runtime>().checked_add(slots)?.checked_add(bitmap)?.checked_add(local_scope)?.checked_add(scratch)?;
    let mapped = align_up(bytes, page)?;
    let memory = Mapping::new(mapped)?;
    // The anonymous zeroed mapping starts with empty counters, inboxes and
    // barriers. Every nonzero field is initialized before publishing any slot.
    unsafe {
        let context = Context::acquire()?;
        let raw = memory.base.as_ptr().cast::<Runtime>();
        let slots = raw.add(1).cast::<Slot>();
        let bits = slots.add(count as usize).cast::<Line<AtomicU64>>();
        let arena = bits.add(words).cast::<u8>();
        (*raw).local_scope = arena;
        let base = arena.add(local_scope);
        (*raw).count = count;
        (*raw).launch = launch;
        (*raw).context = context;
        (*raw).mapped = mapped;
        (*raw).hooks = hooks;
        (*raw).slots = slots;
        (*raw).words = bits;
        #[cfg(target_os = "linux")]
        {
            (&raw mut (*raw).lease).write(None);
            if let Some(p) = &mut plan.placement {
                match p.lease() {
                    Ok(lease) => (*raw).lease = Some(lease),
                    Err(err) => {
                        plan.fail(8, err);
                        (*raw).context.release();
                        return None;
                    }
                }
            }
        }
        let rt = &*raw;
        let state = rt.pool.0.state.get();
        (*state).life = if count == 1 { Life::Running } else { Life::Starting };
        (*state).work = Work::Idle;
        (&raw mut (*state).scope).write(pull::Scope::default());
        for id in 0..count {
            (*slots.add(id as usize)).locality = plan.locality(id);
            #[cfg(target_os = "linux")]
            if let Some(p) = &plan.placement {
                (*slots.add(id as usize)).cpu = p.cpu(id);
            }
            let slot = rt.slot(id);
            slot.handle.get().write(Shard {
                id,
                count,
                rt: raw,
                local: null_mut(),
                scratch_base: base.add(id as usize * stride),
                scratch_cap: hooks.scratch_bytes,
                scratch_used: 0,
            });
            for (i, entry) in slot.inbox.cells.0.iter().enumerate() {
                entry.seq.store(i as u64, Relaxed);
            }
        }
        *rt.slot(0).thread.get() = libc::pthread_self();
        if rt.init() {
            if rt.start(page, plan) {
                #[cfg(target_os = "linux")]
                if rt.lease.is_some() {
                    plan.report.bound = count;
                }
                core::mem::forget(memory);
                return Some(raw);
            }
            rt.destroy(count);
        }
        rt.context.release();
        #[cfg(target_os = "linux")]
        core::ptr::drop_in_place(&raw mut (*raw).lease);
        None
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_stats(raw: *const Runtime, out: *mut Stats) {
    if !out.is_null() {
        unsafe {
            out.write(raw.as_ref().map(Runtime::stats).unwrap_or_default());
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_shutdown_with_stats(
    raw: *mut Runtime,
    dispose: Option<Dispose>,
    ctx: *mut c_void,
    out: *mut Stats,
) {
    let Some(rt) = (unsafe { raw.as_ref() }) else {
        if !out.is_null() {
            unsafe {
                out.write(Stats::default());
            }
        }
        return;
    };
    require(!inside(rt));
    if !matches!(rt.launch, Launch::Batch) {
        require(rt.slot(0).here() && rt.pool.0.lock().scope.closed());
    }
    if matches!(rt.launch, Launch::Hosted) {
        // The host must have observed all worker exits after stop.
        require(rt.pool.0.lock().life == Life::ShuttingDown);
    } else if rt.count > 1 {
        let pool = &rt.pool.0;
        let mut state = pool.lock();
        require(state.life == Life::Running);
        state.life = Life::ShuttingDown;
        rt.shutting_down.store(true, SeqCst);
        drop(state);
        // Release parked receivers before waiting for the dispatcher to finish.
        rt.wake_all();
        let mut state = pool.lock();
        while state.active || state.inline != 0 {
            state.wait(&rt.idle);
        }
        if matches!(rt.launch, Launch::Batch) {
            pool.changed.all();
        } else {
            rt.notify_workers();
        }
        drop(state);
        rt.join(rt.count - 1);
    } else {
        require(!rt.shutting_down.swap(true, SeqCst));
        if rt.single_calls.load(SeqCst) != 0 {
            rt.wake_all();
        }
    }
    // Producers reserve before publishing. Close admission and wait until each
    // outstanding reservation has published, then become the only consumer.
    while rt.single_calls.load(SeqCst) != 0 || rt.senders.load(SeqCst) != 0 {
        unsafe {
            libc::sched_yield();
        }
    }
    let mut destroyed = 0;
    for i in 0..rt.count {
        let inbox = &rt.slot(i).inbox;
        while let Some(mut msg) = inbox.pop(Acquire) {
            destroyed += 1;
            if let Some(drop_msg) = dispose {
                unsafe {
                    drop_msg(&raw mut msg, ctx);
                }
            }
        }
        require(inbox.head.0.get() == inbox.tail.0.load(Relaxed));
    }
    if !out.is_null() {
        unsafe {
            out.write(Stats { shutdowns: 1, messages_destroyed_on_shutdown: destroyed, ..rt.stats() });
        }
    }
    rt.destroy(rt.count);
    rt.context.release();
    let len = rt.mapped;
    unsafe {
        #[cfg(target_os = "linux")]
        core::ptr::drop_in_place(&raw mut (*raw).lease);
        libc::munmap(raw.cast(), len);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_shutdown(
    raw: *mut Runtime,
    dispose: Option<Dispose>,
    ctx: *mut c_void,
) {
    unsafe {
        idris_rt_shard_shutdown_with_stats(raw, dispose, ctx, null_mut());
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_dispatch(rt: *mut Runtime, job: Option<Job>, ctx: *mut c_void) {
    if let Some(job) = job {
        dispatch(rt, Work::Whole(job, ctx));
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_dispatch_range(
    rt: *mut Runtime,
    n: u64,
    job: Option<RangeJob>,
    ctx: *mut c_void,
) {
    if let Some(job) = job {
        dispatch(rt, Work::Range(job, n, ctx));
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_scratch_alloc(
    handle: *mut Shard,
    bytes: usize,
    alignment: usize,
) -> *mut c_void {
    let Some(shard) = (unsafe { handle.as_mut() }) else {
        return null_mut();
    };
    if shard.scratch_base.is_null() || shard.scratch_used > shard.scratch_cap {
        return null_mut();
    }
    let align = if alignment == 0 { align_of::<libc::max_align_t>() } else { alignment };
    if !align.is_power_of_two() {
        return null_mut();
    }
    let pos = unsafe { shard.scratch_base.add(shard.scratch_used) };
    let pad = pos.addr().wrapping_neg() & (align - 1);
    let left = shard.scratch_cap - shard.scratch_used;
    if pad > left || bytes > left - pad {
        return null_mut();
    }
    shard.scratch_used += pad + bytes;
    let used = shard.scratch_used;
    let base = shard.scratch_base;
    if let Some(rt) = unsafe { shard.rt.as_ref() } {
        if let Some(slot) = resolve(handle, rt) {
            let slot = unsafe { &*slot };
            let origin = unsafe { (*slot.handle.get()).scratch_base };
            let depth = base.addr().saturating_sub(origin.addr()) + used;
            increment(&slot.counters.allocs, true);
            if depth as u64 > slot.counters.peak.load(Relaxed) {
                slot.counters.peak.store(depth as u64, Relaxed);
            }
        } else {
            increment(&rt.external.allocs, false);
            rt.external.peak.fetch_max(used as u64, Relaxed);
        }
    }
    unsafe { pos.add(pad).cast() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_scratch_reset(handle: *mut Shard) {
    if !handle.is_null() {
        unsafe {
            (*handle).scratch_used = 0;
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_try_send(
    raw: *mut Runtime,
    dst: u32,
    msg: *mut Message,
) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else {
        return false;
    };
    rt.senders.fetch_add(1, SeqCst);
    let sent = !msg.is_null()
        && dst < rt.count
        && !rt.closed(SeqCst)
        && rt.slot(dst).inbox.push(rt, unsafe { *msg });
    if sent {
        unsafe {
            msg.write(Message::default());
        }
    }
    let home = owner(rt);
    let counters = home.map(|slot| unsafe { &(*slot).counters }).unwrap_or(&rt.external);
    increment(if sent { &counters.sent } else { &counters.rejected }, home.is_some());
    rt.senders.fetch_sub(1, Release);
    sent
}

fn receive(handle: *mut Shard, out: *mut Message, wait: bool) -> bool {
    if handle.is_null() || out.is_null() {
        return false;
    }
    let Some(rt) = (unsafe { (*handle).rt.as_ref() }) else {
        return false;
    };
    let Some(slot) = resolve(handle, rt) else {
        return false;
    };
    let inbox = unsafe { &(*slot).inbox };
    let result = if wait { inbox.pop_wait(rt) } else { inbox.pop(Acquire) };
    if let Some(msg) = result {
        unsafe {
            out.write(msg);
        }
        true
    } else {
        false
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_try_recv(handle: *mut Shard, out: *mut Message) -> bool {
    receive(handle, out, false)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_recv_wait(handle: *mut Shard, out: *mut Message) -> bool {
    receive(handle, out, true)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_cancel(raw: *mut Runtime) {
    if let Some(rt) = unsafe { raw.as_ref() } {
        rt.cancelled.0.store(true, SeqCst);
        rt.wake_all();
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_reset_cancel(raw: *mut Runtime) {
    if let Some(rt) = unsafe { raw.as_ref() } {
        rt.cancelled.0.store(false, SeqCst);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_is_cancelled(raw: *const Runtime) -> bool {
    unsafe { raw.as_ref() }.is_some_and(|rt| rt.cancelled.0.load(Acquire))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_barrier(handle: *mut Shard) {
    let Some(shard) = (unsafe { handle.as_ref() }) else {
        return;
    };
    let Some(rt) = (unsafe { shard.rt.as_ref() }) else {
        return;
    };
    if shard.count <= 1 {
        return;
    }
    let gate = &rt.barrier.0;
    let mut state = gate.lock();
    let epoch = state.epoch;
    state.arrived += 1;
    if state.arrived == shard.count {
        state.arrived = 0;
        state.epoch = epoch.wrapping_add(1);
        gate.changed.all();
    } else {
        while state.epoch == epoch {
            state.wait(&gate.changed);
        }
    }
}
