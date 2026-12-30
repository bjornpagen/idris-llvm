// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Persistent worker pool and bounded, ownership-transferring mailboxes.
//! The worker pool links as one archive member. Only live pools need a pthread key.
#![no_std]

use core::{
    cell::UnsafeCell,
    ffi::c_void,
    mem::{MaybeUninit, align_of, size_of},
    ops::{Deref, DerefMut},
    ptr::{null, null_mut},
    sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering::{self, Acquire, Relaxed, Release, SeqCst}},
};
use libc::{pthread_attr_t, pthread_cond_t, pthread_key_t, pthread_mutex_t, pthread_t};

mod admission;
mod batch;
mod hosted;
mod ordered;
mod pull;
#[cfg(target_os = "linux")]
mod topology;
pub use admission::*;
pub use hosted::*;
pub use pull::*;

const CAP: usize = 256;
const DEFAULT_SCRATCH: usize = 64 * 1024;
const _: () = assert!(usize::BITS == 64 && CAP.is_power_of_two() && size_of::<Message>() == 32);

#[repr(align(128))]
struct Line<T>(T);

type Job = unsafe extern "C" fn(*mut Shard, *mut c_void);
type RangeJob = unsafe extern "C" fn(*mut Shard, u64, u64, *mut c_void);
type Dispose = unsafe extern "C" fn(*mut Message, *mut c_void);
type Start = extern "C" fn(*mut c_void) -> *mut c_void;
type RowEntry = unsafe extern "C" fn(*mut *mut c_void, i64, i64);
type Spawn = unsafe extern "C" fn(*mut pthread_t, *const pthread_attr_t, Start, *mut c_void) -> libc::c_int;
type Work = Option<(Job, *mut c_void)>;

#[derive(Clone, Copy)]
enum Launch { Batch, Native(Start), Hosted }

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
pub struct Message { tag: u64, word0: u64, word1: u64, src_shard: u32, flags: u32 }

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

pub struct RowPlan { entry: RowEntry, rows: i64, span: i64 }
const _: () = assert!(size_of::<RowPlan>() <= 64 && align_of::<RowPlan>() <= align_of::<u64>());

struct RangeCall { job: RangeJob, total: u64, ctx: *mut c_void }

#[inline(always)]
fn require(ok: bool) { if !ok { unsafe { libc::abort() } } }

struct Signal(UnsafeCell<pthread_cond_t>);

impl Signal {
    const fn new() -> Self { Self(UnsafeCell::new(libc::PTHREAD_COND_INITIALIZER)) }
    fn destroy(&self) { require(unsafe { libc::pthread_cond_destroy(self.0.get()) } == 0) }
    fn one(&self) { require(unsafe { libc::pthread_cond_signal(self.0.get()) } == 0) }
    fn all(&self) { require(unsafe { libc::pthread_cond_broadcast(self.0.get()) } == 0) }
}

struct Gate<T> { mutex: UnsafeCell<pthread_mutex_t>, changed: Signal, state: UnsafeCell<T> }
unsafe impl<T: Send> Sync for Gate<T> {}
struct Guard<'a, T>(&'a Gate<T>);

impl<T> Gate<T> {
    const fn new(state: T) -> Self {
        Self { mutex: UnsafeCell::new(libc::PTHREAD_MUTEX_INITIALIZER), changed: Signal::new(), state: UnsafeCell::new(state) }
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

impl<T> Deref for Guard<'_, T> { type Target = T; fn deref(&self) -> &T { unsafe { &*self.0.state.get() } } }
impl<T> DerefMut for Guard<'_, T> { fn deref_mut(&mut self) -> &mut T { unsafe { &mut *self.0.state.get() } } }
impl<T> Drop for Guard<'_, T> {
    fn drop(&mut self) { require(unsafe { libc::pthread_mutex_unlock(self.0.mutex.get()) } == 0); }
}

struct Inbox {
    wake: Gate<(u32, u32)>,
    cells: UnsafeCell<[Message; CAP]>,
}

impl Inbox {
    fn notify(&self) { let _lock = self.wake.lock(); self.wake.changed.all(); }

    fn push(&self, rt: &Runtime, msg: Message) -> bool {
        let mut q = self.wake.lock();
        if rt.closed(SeqCst) || (*q).1 as usize == CAP { return false; }
        let idx = (*q).0.wrapping_add((*q).1) as usize & (CAP - 1);
        unsafe { (*self.cells.get()).as_mut_ptr().add(idx).write(msg); }
        (*q).1 += 1;
        if (*q).1 == 1 { self.wake.changed.one(); }
        true
    }

    fn pop(&self, rt: &Runtime, wait: bool) -> Option<Message> {
        if wait && rt.closed(Acquire) { return None; }
        let mut q = self.wake.lock();
        while (*q).1 == 0 {
            if !wait || rt.closed(SeqCst) { return None; }
            q.wait(&self.wake.changed);
        }
        let idx = (*q).0 as usize & (CAP - 1);
        let msg = unsafe { (*self.cells.get()).as_ptr().add(idx).read() };
        (*q).0 = (*q).0.wrapping_add(1);
        (*q).1 -= 1;
        Some(msg)
    }
}

#[derive(Default)]
struct Counters { allocs: AtomicU64, peak: AtomicU64, sent: AtomicU64, rejected: AtomicU64 }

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

impl Slot {
    fn here(&self) -> bool { unsafe { libc::pthread_equal(*self.thread.get(), libc::pthread_self()) != 0 } }
}

#[repr(u8)]
#[derive(PartialEq, Eq)]
enum Life { Starting, Initializing, Running, Aborting, ShuttingDown }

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

struct Barrier { arrived: u32, epoch: u64 }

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
    dispatches: Line<AtomicU64>,
    starts: AtomicU64,
    external: Counters,
    pool: Line<Gate<Dispatch>>,
    done: Signal,
    idle: Signal,
    barrier: Line<Gate<Barrier>>,
}

impl Runtime {
    fn slot(&self, i: u32) -> &Slot { require(i < self.count); unsafe { &*self.slots.add(i as usize) } }
    fn closed(&self, order: Ordering) -> bool { self.shutting_down.load(order) || self.cancelled.0.load(order) }
    fn wake_all(&self) { for i in 0..self.count { self.slot(i).inbox.notify(); } }
    fn stats(&self) -> Stats {
        let mut s = Stats {
            worker_starts: self.starts.load(Acquire),
            dispatches: self.dispatches.0.load(Acquire),
            ..Stats::default()
        };
        for c in core::iter::once(&self.external).chain((0..self.count).map(|i| &self.slot(i).counters)) {
            s.scratch_allocs += c.allocs.load(Acquire);
            s.scratch_peak_bytes = s.scratch_peak_bytes.max(c.peak.load(Acquire));
            s.messages_sent += c.sent.load(Acquire);
            s.messages_rejected += c.rejected.load(Acquire);
        }
        s
    }
}

struct Active { handle: *mut Shard, owner: *const Slot, outer: *const Active }

struct Context(pthread_key_t);
static KEYS: Gate<(usize, pthread_key_t)> = Gate::new((0, 0));

impl Context {
    fn acquire() -> Option<Self> {
        let mut k = KEYS.lock();
        ((*k).0 != 0 || unsafe { libc::pthread_key_create(&mut (*k).1, None) } == 0).then(|| { (*k).0 += 1; Self((*k).1) })
    }
    fn release(&self) {
        let mut k = KEYS.lock();
        (*k).0 -= 1;
        if (*k).0 == 0 { require(unsafe { libc::pthread_key_delete(self.0) } == 0); }
    }

    #[inline]
    fn current(&self) -> *const Active { unsafe { libc::pthread_getspecific(self.0).cast() } }

    fn run(&self, handle: *mut Shard, owner: *const Slot, outer: *const Active, work: Work) {
        let (job, ctx) = work.unwrap_or_else(|| unsafe { libc::abort() });
        let frame = Active { handle, owner, outer };
        unsafe {
            require(libc::pthread_setspecific(self.0, (&raw const frame).cast()) == 0);
            job(handle, ctx);
            require(libc::pthread_setspecific(self.0, outer.cast()) == 0);
        }
    }
}

fn inside(rt: &Runtime) -> bool {
    let mut cursor = rt.context.current();
    while let Some(frame) = unsafe { cursor.as_ref() } {
        if core::ptr::eq(unsafe { (*frame.handle).rt }, rt) { return true; }
        cursor = frame.outer;
    }
    false
}

fn owner(rt: &Runtime) -> Option<*const Slot> {
    let slot = unsafe { rt.context.current().as_ref() }?.owner;
    (!slot.is_null() && core::ptr::eq(unsafe { (*(*slot).handle.get()).rt }, rt)).then_some(slot)
}

fn resolve(handle: *mut Shard, rt: &Runtime) -> Option<*const Slot> {
    let id = unsafe { (*handle).id };
    if id < rt.count && handle == rt.slot(id).handle.get() { Some(rt.slot(id)) } else { owner(rt) }
}

fn run_reentrant(rt: *mut Runtime, outer: *const Active, work: Work) {
    let mut scratch = Line(MaybeUninit::<[u8; 4096]>::uninit());
    let (base, cap, owner) = match unsafe { outer.as_ref() } {
        Some(f) => {
            let p = unsafe { &*f.handle };
            let ok = !p.scratch_base.is_null() && p.scratch_used <= p.scratch_cap;
            let (b, c) = if ok { (unsafe { p.scratch_base.add(p.scratch_used) }, p.scratch_cap - p.scratch_used) } else { (null_mut(), 0) };
            (b, c, f.owner)
        }
        None => (scratch.0.as_mut_ptr().cast(), 4096, null()),
    };
    let mut child = Shard { id: 0, count: 1, rt, local: null_mut(), scratch_base: base, scratch_cap: cap, scratch_used: 0 };
    unsafe { (*rt).context.run(&raw mut child, owner, outer, work) };
}

fn dispatch(raw: *mut Runtime, work: Work, exclusive: bool) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    require(matches!(rt.launch, Launch::Batch));
    let outer = rt.context.current();
    if let Some(frame) = unsafe { outer.as_ref() }.filter(|f| unsafe { (*f.handle).rt == raw }) {
        if exclusive { return false; }
        rt.dispatches.0.fetch_add(1, Relaxed);
        run_reentrant(raw, frame, work);
        return true;
    }
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    if state.life != Life::Running || (exclusive && (state.active || state.inline != 0)) { return false; }
    rt.dispatches.0.fetch_add(1, Relaxed);
    if state.active {
        state.inline += 1;
        drop(state);
        run_reentrant(raw, outer, work);
        let mut state = pool.lock();
        require(state.inline > 0);
        state.inline -= 1;
        if state.inline == 0 && !state.active { rt.idle.all(); }
        return true;
    }
    state.active = true;
    if rt.count > 1 {
        state.work = work;
        state.pending = rt.count - 1;
        state.generation = state.generation.wrapping_add(1);
        pool.changed.all();
    }
    drop(state);
    let slot = rt.slot(0);
    rt.context.run(slot.handle.get(), slot, outer, work);
    let mut state = pool.lock();
    while state.pending != 0 { state.wait(&rt.done); }
    state.work = None;
    state.active = false;
    if state.inline == 0 { rt.idle.all(); }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_attach(arg: *mut c_void) -> *mut Shard {
    let slot = unsafe { &*arg.cast::<Slot>() };
    let rt = unsafe { &*(*slot.handle.get()).rt };
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    while state.life == Life::Starting { state.wait(&pool.changed); }
    if state.life != Life::Initializing { return null_mut(); }
    drop(state);
    if let Some(start) = rt.hooks.start_thread { unsafe { start(); } }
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
            if state.ready == rt.count - 1 { rt.done.one(); }
        } else {
            state.life = Life::Aborting;
            rt.done.one();
            pool.changed.all();
        }
    }
    while state.life == Life::Initializing { state.wait(&pool.changed); }
    state.life == Life::Running || (state.life == Life::ShuttingDown && state.ready == rt.count - 1)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_primary(raw: *mut Runtime) -> *mut Shard {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return null_mut() };
    if !matches!(rt.launch, Launch::Batch) && rt.slot(0).here() { rt.slot(0).handle.get() } else { null_mut() }
}

extern "C" fn worker(arg: *mut c_void) -> *mut c_void {
    let handle = unsafe { idris_rt_shard_attach(arg) };
    if handle.is_null() || !unsafe { idris_rt_shard_ready(handle, true) } { return null_mut(); }
    let slot = unsafe { &*arg.cast::<Slot>() };
    let rt = unsafe { &*(*handle).rt };
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    let mut seen = 0;
    loop {
        while state.generation == seen && state.life == Life::Running { state.wait(&pool.changed); }
        if state.generation == seen { return null_mut(); }
        seen = state.generation;
        let work = state.work;
        drop(state);
        rt.context.run(slot.handle.get(), slot, null(), work);
        state = pool.lock();
        state.pending -= 1;
        if state.pending == 0 { rt.done.one(); }
    }
}

fn align_up(n: usize, alignment: usize) -> Option<usize> {
    Some(n.checked_add(alignment - 1)? & !(alignment - 1))
}

struct Mapping { base: core::ptr::NonNull<u8>, bytes: usize }

impl Mapping {
    fn new(bytes: usize) -> Option<Self> {
        if bytes == 0 || bytes > isize::MAX as usize { return None; }
        unsafe {
            let mem = libc::mmap(null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0);
            if mem == libc::MAP_FAILED { return None; }
            core::ptr::NonNull::new(mem.cast()).map(|base| Self { base, bytes }).or_else(|| {
                libc::munmap(mem, bytes);
                None
            })
        }
    }
}

impl Drop for Mapping {
    fn drop(&mut self) { unsafe { libc::munmap(self.base.as_ptr().cast(), self.bytes); } }
}

struct Attr(MaybeUninit<pthread_attr_t>);
impl Drop for Attr { fn drop(&mut self) { require(unsafe { libc::pthread_attr_destroy(self.0.as_mut_ptr()) } == 0); } }

impl Runtime {
    unsafe fn teardown(raw: *mut Self) {
        let rt = unsafe { &*raw };
        for i in 0..rt.count {
            if !matches!(rt.launch, Launch::Batch) { rt.slot(i).runnable.destroy(); }
            rt.slot(i).inbox.wake.destroy();
        }
        rt.barrier.0.destroy();
        rt.idle.destroy();
        rt.done.destroy();
        rt.pool.0.destroy();
        rt.context.release();
        #[cfg(target_os = "linux")]
        unsafe { core::ptr::drop_in_place(&raw mut (*raw).lease); }
    }
    fn join(&self, spawned: u32) {
        for i in 1..=spawned {
            require(unsafe { libc::pthread_join(*self.slot(i).thread.get(), null_mut()) } == 0);
        }
    }
    fn start(&self, page: usize, plan: &mut admission::Plan) -> bool {
        if self.count == 1 { return true; }
        let entry = match self.launch {
            Launch::Batch => worker,
            Launch::Native(entry) => entry,
            Launch::Hosted => { self.pool.0.lock().life = Life::Initializing; return true; }
        };
        let mut attr = Attr(MaybeUninit::uninit());
        if unsafe { libc::pthread_attr_init(attr.0.as_mut_ptr()) } != 0 { core::mem::forget(attr); return false; }
        if let Some(requested) = self.hooks.stack_bytes.map(|f| unsafe { f() } as usize).filter(|&n| n != 0)
            && !align_up(requested.max(libc::PTHREAD_STACK_MIN), page)
                .is_some_and(|n| unsafe { libc::pthread_attr_setstacksize(attr.0.as_mut_ptr(), n) == 0 })
        {
            plan.fail(7, libc::EINVAL);
            return false;
        }
        unsafe extern "C" { fn idris_rt_enter_multi(); }
        unsafe { idris_rt_enter_multi() };
        let spawn = self.hooks.create_thread.unwrap_or(libc::pthread_create);
        let mut spawned = 0;
        for i in 1..self.count {
            let slot = self.slot(i);
            #[cfg(target_os = "linux")]
            if let Some(p) = &mut plan.placement && let Err(err) = p.bind(i, attr.0.as_mut_ptr()) { plan.fail(8, err); break; }
            let err = unsafe { spawn(slot.thread.get(), attr.0.as_mut_ptr(), entry, (slot as *const Slot).cast_mut().cast()) };
            if err != 0 { plan.fail(9, err); break; }
            spawned += 1;
        }
        drop(attr);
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
        if !self.commit(state) { self.join(spawned); plan.fail(10, 0); return false; }
        true
    }

    fn commit(&self, mut state: Guard<'_, Dispatch>) -> bool {
        let spawned = self.count - 1;
        while state.life == Life::Initializing && state.ready < spawned { state.wait(&self.done); }
        if state.life != Life::Initializing { return false; }
        state.life = Life::Running;
        self.pool.0.changed.all();
        true
    }
}

fn open(plan: &mut admission::Plan, mut hooks: Hooks, launch: Launch) -> Option<*mut Runtime> {
    let count = plan.count.get();
    let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).ok()?;
    if !page.is_power_of_two() || page < align_of::<Runtime>() { return None; }
    if hooks.scratch_bytes == 0 { hooks.scratch_bytes = DEFAULT_SCRATCH; }
    let stride = align_up(hooks.scratch_bytes, align_of::<Slot>())?;
    let words = (count as usize).div_ceil(64);
    let local_scope = if matches!(launch, Launch::Batch) { 0 } else { align_up(pull::scope_bytes(), align_of::<Slot>())? };
    let total = size_of::<Runtime>()
        .checked_add(size_of::<Slot>().checked_mul(count as usize)?)?
        .checked_add(size_of::<Line<AtomicU64>>().checked_mul(words)?)?
        .checked_add(local_scope)?
        .checked_add(stride.checked_mul(count as usize)?)?;
    let mapped = align_up(total, page)?;
    let memory = Mapping::new(mapped)?;
    unsafe {
        let context = Context::acquire()?;
        let raw = memory.base.as_ptr().cast::<Runtime>();
        let slots = raw.add(1).cast::<Slot>();
        let bits = slots.add(count as usize).cast::<Line<AtomicU64>>();
        let arena = bits.add(words).cast::<u8>();
        let base = arena.add(local_scope);
        #[cfg(target_os = "linux")]
        let lease = match &mut plan.placement {
            Some(p) => match p.lease() { Ok(l) => Some(l), Err(err) => { plan.fail(8, err); context.release(); return None; } },
            None => None,
        };
        raw.write(Runtime {
            count, launch, context, mapped, hooks, slots, words: bits, local_scope: arena,
            #[cfg(target_os = "linux")] lease,
            cancelled: Line(AtomicBool::new(false)), shutting_down: AtomicBool::new(false),
            senders: AtomicU32::new(0), dispatches: Line(AtomicU64::new(0)), starts: AtomicU64::new(0),
            external: Counters::default(),
            pool: Line(Gate::new(Dispatch {
                life: if count == 1 { Life::Running } else { Life::Starting },
                work: None, generation: 0, active: false, inline: 0, ready: 0, pending: 0, scope: pull::Scope::EMPTY,
            })),
            done: Signal::new(), idle: Signal::new(), barrier: Line(Gate::new(Barrier { arrived: 0, epoch: 0 })),
        });
        let rt = &*raw;
        for id in 0..count {
            let slot_ptr = slots.add(id as usize);
            (&raw mut (*slot_ptr).locality).write(plan.locality(id));
            (&raw mut (*slot_ptr).inbox.wake).write(Gate::new((0, 0)));
            if !matches!(launch, Launch::Batch) { (&raw mut (*slot_ptr).runnable).write(Signal::new()); }
            #[cfg(target_os = "linux")]
            if let Some(p) = &plan.placement { (*slot_ptr).cpu = p.cpu(id); }
            (*slot_ptr).handle.get().write(Shard {
                id, count, rt: raw, local: null_mut(),
                scratch_base: base.add(id as usize * stride), scratch_cap: hooks.scratch_bytes, scratch_used: 0,
            });
        }
        *rt.slot(0).thread.get() = libc::pthread_self();
        if rt.start(page, plan) {
            #[cfg(target_os = "linux")]
            if rt.lease.is_some() { plan.report.bound = count; }
            core::mem::forget(memory);
            return Some(raw);
        }
        Runtime::teardown(raw);
        None
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_stats(raw: *const Runtime, out: *mut Stats) {
    if !out.is_null() { unsafe { out.write(raw.as_ref().map(Runtime::stats).unwrap_or_default()); } }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_shutdown_with_stats(
    raw: *mut Runtime, dispose: Option<Dispose>, ctx: *mut c_void, out: *mut Stats,
) {
    let Some(rt) = (unsafe { raw.as_ref() }) else {
        if !out.is_null() { unsafe { out.write(Stats::default()); } }
        return;
    };
    require(!inside(rt));
    let pool = &rt.pool.0;
    let mut state = pool.lock();
    if !matches!(rt.launch, Launch::Batch) { require(rt.slot(0).here() && state.scope.closed()); }
    if matches!(rt.launch, Launch::Hosted) {
        require(state.life == Life::ShuttingDown);
        drop(state);
    } else {
        require(state.life == Life::Running);
        state.life = Life::ShuttingDown;
        rt.shutting_down.store(true, SeqCst);
        drop(state);
        rt.wake_all();
        let mut state = pool.lock();
        while state.active || state.inline != 0 { state.wait(&rt.idle); }
        if rt.count > 1 {
            if matches!(rt.launch, Launch::Batch) { pool.changed.all(); } else { rt.notify_workers(); }
            drop(state);
            rt.join(rt.count - 1);
        }
    }
    while rt.senders.load(SeqCst) != 0 { unsafe { libc::sched_yield(); } }
    let mut destroyed = 0;
    for i in 0..rt.count {
        let inbox = &rt.slot(i).inbox;
        while let Some(mut msg) = inbox.pop(rt, false) {
            destroyed += 1;
            if let Some(drop_msg) = dispose { unsafe { drop_msg(&raw mut msg, ctx); } }
        }
    }
    if !out.is_null() {
        unsafe { out.write(Stats { shutdowns: 1, messages_destroyed_on_shutdown: destroyed, ..rt.stats() }); }
    }
    let len = rt.mapped;
    unsafe { Runtime::teardown(raw); libc::munmap(raw.cast(), len); }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_shutdown(raw: *mut Runtime, dispose: Option<Dispose>, ctx: *mut c_void) {
    unsafe { idris_rt_shard_shutdown_with_stats(raw, dispose, ctx, null_mut()); }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_dispatch(rt: *mut Runtime, job: Option<Job>, ctx: *mut c_void) {
    if let Some(job) = job { dispatch(rt, Some((job, ctx)), false); }
}

unsafe extern "C" fn run_range(handle: *mut Shard, raw: *mut c_void) {
    let call = unsafe { &*raw.cast::<RangeCall>() };
    let r = unsafe { batch::interval(call.total, (*handle).id, (*handle).count) };
    unsafe { (call.job)(handle, r.start, r.end, call.ctx) };
}

fn dispatch_range(rt: *mut Runtime, total: u64, job: RangeJob, ctx: *mut c_void, exclusive: bool) -> bool {
    let call = RangeCall { job, total, ctx };
    dispatch(rt, Some((run_range, (&raw const call).cast_mut().cast())), exclusive)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_dispatch_range(rt: *mut Runtime, n: u64, job: Option<RangeJob>, ctx: *mut c_void) {
    if let Some(job) = job { dispatch_range(rt, n, job, ctx, false); }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_prepare_rows(plan: *mut RowPlan, rows: i64, span: i64, entry: Option<RowEntry>) -> bool {
    let Some(entry) = entry else { return false };
    if plan.is_null() || rows < 0 || span <= 0 { return false; }
    unsafe { plan.write(RowPlan { entry, rows, span }) };
    true
}

unsafe extern "C" fn run_rows(_: *mut Shard, start: u64, end: u64, raw: *mut c_void) {
    let &(plan, args) = unsafe { &*raw.cast::<(&RowPlan, *mut *mut c_void)>() };
    let (mut at, end) = (start as i64, end as i64);
    while at < end {
        let next = at + (end - at).min(plan.span);
        unsafe { (plan.entry)(args, at, next) };
        at = next;
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_run_rows(raw: *mut Runtime, plan: *const RowPlan, args: *mut *mut c_void) -> bool {
    let (Some(rt), Some(plan)) = (unsafe { raw.as_ref() }, unsafe { plan.as_ref() }) else { return false };
    if !matches!(rt.launch, Launch::Batch) { return false; }
    if plan.rows == 0 { return true; }
    if args.is_null() { return false; }
    let call = (plan, args);
    dispatch_range(raw, plan.rows as u64, run_rows, (&raw const call).cast_mut().cast(), true)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_scratch_alloc(handle: *mut Shard, bytes: usize, alignment: usize) -> *mut c_void {
    let Some(shard) = (unsafe { handle.as_mut() }) else { return null_mut() };
    if shard.scratch_base.is_null() || shard.scratch_used > shard.scratch_cap { return null_mut(); }
    let align = if alignment == 0 { align_of::<libc::max_align_t>() } else { alignment };
    if !align.is_power_of_two() { return null_mut(); }
    let pos = unsafe { shard.scratch_base.add(shard.scratch_used) };
    let pad = pos.addr().wrapping_neg() & (align - 1);
    let left = shard.scratch_cap - shard.scratch_used;
    if pad > left || bytes > left - pad { return null_mut(); }
    shard.scratch_used += pad + bytes;
    if let Some(rt) = unsafe { shard.rt.as_ref() } {
        let (c, depth) = match resolve(handle, rt) {
            Some(s) => (unsafe { &(*s).counters }, shard.scratch_base.addr().saturating_sub(unsafe { (*(*s).handle.get()).scratch_base }.addr()) + shard.scratch_used),
            None => (&rt.external, shard.scratch_used),
        };
        c.allocs.fetch_add(1, Relaxed);
        c.peak.fetch_max(depth as u64, Relaxed);
    }
    unsafe { pos.add(pad).cast() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_scratch_reset(handle: *mut Shard) {
    if !handle.is_null() { unsafe { (*handle).scratch_used = 0; } }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_try_send(raw: *mut Runtime, dst: u32, msg: *mut Message) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    rt.senders.fetch_add(1, SeqCst);
    let sent = !msg.is_null() && dst < rt.count && !rt.closed(SeqCst) && rt.slot(dst).inbox.push(rt, unsafe { *msg });
    if sent { unsafe { msg.write(Message::default()); } }
    let c = owner(rt).map_or(&rt.external, |slot| unsafe { &(*slot).counters });
    (if sent { &c.sent } else { &c.rejected }).fetch_add(1, Relaxed);
    rt.senders.fetch_sub(1, Release);
    sent
}

fn receive(handle: *mut Shard, out: *mut Message, wait: bool) -> bool {
    let Some(rt) = (unsafe { handle.as_ref().and_then(|s| s.rt.as_ref()) }).filter(|_| !out.is_null()) else { return false };
    let Some(slot) = resolve(handle, rt) else { return false };
    let Some(msg) = (unsafe { (*slot).inbox.pop(rt, wait) }) else { return false };
    unsafe { out.write(msg); }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_try_recv(handle: *mut Shard, out: *mut Message) -> bool { receive(handle, out, false) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_recv_wait(handle: *mut Shard, out: *mut Message) -> bool { receive(handle, out, true) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_cancel(raw: *mut Runtime) {
    if let Some(rt) = unsafe { raw.as_ref() } { rt.cancelled.0.store(true, SeqCst); rt.wake_all(); }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_reset_cancel(raw: *mut Runtime) {
    if let Some(rt) = unsafe { raw.as_ref() } { rt.cancelled.0.store(false, SeqCst); }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_is_cancelled(raw: *const Runtime) -> bool {
    unsafe { raw.as_ref() }.is_some_and(|rt| rt.cancelled.0.load(Acquire))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_barrier(handle: *mut Shard) {
    let Some(shard) = (unsafe { handle.as_ref() }) else { return };
    let Some(rt) = (unsafe { shard.rt.as_ref() }) else { return };
    if shard.count <= 1 { return; }
    let gate = &rt.barrier.0;
    let mut state = gate.lock();
    let epoch = state.epoch;
    state.arrived += 1;
    if state.arrived == shard.count {
        state.arrived = 0;
        state.epoch = epoch.wrapping_add(1);
        gate.changed.all();
    } else {
        while state.epoch == epoch { state.wait(&gate.changed); }
    }
}
