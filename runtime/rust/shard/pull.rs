// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A generated worker pulls closed descriptors. The pool gate publishes
//! tasks, protects queue links and retires the whole reserved generation.
//! Independent leaves borrow disjoint intervals from the same atomic
//! cursors as Rust jobs. Only admission and final retirement need the gate.
//! No borrowed user payload or continuation enters the scheduler.

use super::{AtomicU64, Guard, Life, Mapping, Relaxed, Runtime, Shard, ordered::Ordinals, require};
use core::ptr::NonNull;

#[path = "../reactor/native/progress.rs"]
mod progress;
use progress::{Progress, idris_rt_reactor_activity};

// Only parked workers lend their endpoint to the pool. The owner removes
// that loan under the same gate before returning to any user code.
#[repr(u8)]
pub(super) enum Parked {
    Awake = 0,
    Cpu,
    Reactor(NonNull<Progress>),
}

pub(super) const LOCAL: u32 = 1;
const CANCEL: u32 = 2;
const RESUME: u32 = 4;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Descriptor {
    pub(crate) token: u64,
    pub(crate) parent: u64,
    pub(crate) input: u64,
    pub(crate) output: u64,
    pub(crate) family: u32,
    pub(crate) home: u32,
    pub(crate) flags: u32,
    pub(crate) group: u32,
}

// Fresh identities survive address reuse. Never recycle an arm even when
// a task repeatedly suspends. Only reservation and arming touch this word.
fn identities(count: u64) -> Option<u64> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.try_update(Relaxed, Relaxed, |n| n.checked_add(count)).ok()
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Queued,
    Running(Wake),
    Waiting(u64),
    Suspended(NonNull<Progress>, u64),
    JoiningChildren,
    Published { status: u32, result: u64 },
}

#[derive(Clone, Copy, PartialEq)]
enum Wake {
    Quiet,
    Armed(u64),
    Fired(u64),
}

struct Task {
    job: Descriptor,
    phase: Phase,
    owner: u32,
    children: u32,
    loans: u32,
    // While running, the thread owns this count instead.
    futures: usize,
    prev: u64,
    next: u64,
}

// One initialized prefix of a preallocated array. The whole range of
// identities was checked and reserved with the epoch. No removal can
// rewind this cursor, even when a payload's last reader has returned.
struct Tickets<T> {
    base: *mut T,
    first: u64,
    issued: u32,
    limit: u32,
}

impl<T> Default for Tickets<T> {
    fn default() -> Self {
        Self { base: core::ptr::null_mut(), first: 0, issued: 0, limit: 0 }
    }
}

impl<T> Tickets<T> {
    fn issue(&mut self, init: impl FnOnce(u64) -> T) -> Option<(u64, *mut T)> {
        if self.issued == self.limit { return None; }
        let id = self.first + u64::from(self.issued);
        let slot = unsafe { self.base.add(self.issued as usize) };
        unsafe { slot.write(init(id)) };
        self.issued += 1;
        Some((id, slot))
    }

    fn get(&self, id: u64) -> Option<*mut T> {
        let i = id.checked_sub(self.first)?;
        (i < u64::from(self.issued)).then(|| unsafe { self.base.add(i as usize) })
    }
}

// Both arrays belong to the same scope. The borrower pins the task's
// slot until repayment. Only the captured byte charge can be recycled.
struct Loan {
    task: NonNull<Task>,
    bytes: u64,
}

#[derive(Default)]
struct Queue {
    head: u64,
    tail: u64,
}

// Each group has an addressed FIFO and a transferable deque per shard.
struct Group {
    local: Queue,
    mobile: Queue,
    service: u64,
    shares: u32,
}

pub(super) struct Queues {
    active: u64,
    // Only this shard lends or reclaims its tasks' join rights. A
    // continuation always returns here, even after a foreign wake.
    waiting_futures: usize,
    started: u64,
    floor: u64,
}

// An inactive scope has zero leaves, so its slot payload denotes the
// empty span. This also makes the zero-filled shard mapping valid.
#[repr(u8)]
#[derive(Clone, Copy)]
enum Payload {
    Slots { base: u64, stride: u64 },
    Ordinals(Ordinals),
}

impl Default for Payload {
    fn default() -> Self {
        Self::Slots { base: 0, stride: 0 }
    }
}

#[derive(Clone, Copy, Default)]
struct Leaves {
    count: u64,
    payload: Payload,
    family: u32,
}

// Only the executing thread touches this slot. The charged leaves remain
// outstanding in Scope until this worker has dropped its last reference.
#[derive(Default)]
pub(super) struct Claims {
    leaves: Leaves,
    epoch: u64,
    active: u64,
    charged: u64,
    indices: core::ops::Range<u64>,
    lane: u32,
}

impl Claims {
    fn next(&mut self, rt: &Runtime, id: u32) -> Option<Descriptor> {
        if self.indices.is_empty() {
            self.indices = rt.claim(self.leaves.count, id, &mut self.lane)?;
        }
        let i = self.indices.start;
        let input = match self.leaves.payload {
            Payload::Slots { base, stride } => {
                self.indices.start += 1;
                base + i * stride
            }
            Payload::Ordinals(scan) => {
                self.indices.start = self.indices.end;
                scan.begin(rt, id, self.leaves.family, i, self.indices.end, self.leaves.count + 1)
            }
        };
        self.active = self.epoch + 1 + i;
        self.charged += self.indices.start - i;
        Some(Descriptor {
            token: self.active,
            parent: 0,
            input,
            output: i,
            family: self.leaves.family,
            home: self.lane,
            flags: 0,
            group: 0,
        })
    }

    fn publish(&mut self, rt: &Runtime, id: u32) {
        if let Payload::Ordinals(scan) = &mut self.leaves.payload {
            let first = self.active - self.epoch - 1;
            scan.publish(rt, id, first, self.indices.end, self.leaves.count + 1);
        }
        self.active = 0;
    }

    // A charged interval pins its epoch through the last register read.
    // Merge under the publication gate before returning that credit.
    fn flush(&self, scope: &mut Scope) {
        require(self.epoch == scope.epoch && self.charged <= scope.remaining);
        if let Payload::Ordinals(scan) = self.leaves.payload {
            let Payload::Ordinals(total) = &mut scope.leaves.payload else { unsafe { libc::abort() } };
            total.minimum = total.minimum.min(scan.minimum);
        }
        scope.remaining -= self.charged;
    }
}

#[derive(Default)]
pub(super) struct Scope {
    _memory: Option<Mapping>,
    leaves: Leaves,
    epoch: u64,
    tasks: Tickets<Task>,
    receipts: Tickets<Option<Loan>>,
    groups: *mut Group,
    classes: u32,
    remaining: u64,
    mobile: u32,
    available: u64,
    cancelling: bool,
}

// All park transitions are under the pool gate. Marking a sleeper
// runnable consumes its wake, so successive injections can select different
// peers without racing the condition wait or losing addressed work.
impl Runtime {
    fn notify_worker(&self, id: u32) -> bool {
        let slot = self.slot(id);
        match unsafe { slot.parked.get().replace(Parked::Awake) } {
            Parked::Awake => return false,
            Parked::Cpu => slot.runnable.one(),
            Parked::Reactor(endpoint) => unsafe { (endpoint.as_ref().signal)(endpoint.as_ptr()) },
        }
        true
    }

    pub(super) fn notify_workers(&self) {
        for id in 0..self.count {
            self.notify_worker(id);
        }
    }
}

fn cpu_time() -> u64 {
    let mut time = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut time) };
    (time.tv_sec as u64).saturating_mul(1_000_000_000).saturating_add(time.tv_nsec as u64)
}

// The domain grants enough resident descriptor space for one request
// with one scheduling class. Larger scopes reserve a mapping at admission.
pub(super) fn scope_bytes(width: u32) -> usize {
    size_of::<Task>() + width as usize * size_of::<Group>()
}

impl Scope {
    pub(super) fn closed(&self) -> bool {
        self.epoch == 0
    }

    fn create(rt: &Runtime, capacity: u32, receipts: u32, bytes: u64, shares: &[u32]) -> Option<Self> {
        if capacity == 0 || shares.is_empty() || shares.contains(&0) {
            return None;
        }
        let classes = shares.len() as u32;
        let entries = rt.count as usize * shares.len();
        let tasks_len = capacity as usize * size_of::<Task>();
        let loans_len = receipts as usize * size_of::<Option<Loan>>();
        let total = entries.checked_mul(size_of::<Group>())?.checked_add(tasks_len + loans_len)?;
        let memory = if total <= scope_bytes(rt.count) { None } else { Some(Mapping::new(total)?) };
        let epoch = identities(1 + u64::from(capacity) + u64::from(receipts))?;
        let base = memory.as_ref().map_or(rt.local_scope, |m| m.base.as_ptr());
        let tasks = Tickets { base: base.cast(), first: epoch + 1, issued: 0, limit: capacity };
        let receipts = Tickets {
            base: unsafe { base.add(tasks_len).cast() },
            first: tasks.first + u64::from(capacity), issued: 0, limit: receipts,
        };
        let groups = unsafe { base.add(tasks_len + loans_len).cast::<Group>() };
        for (index, &weight) in shares.iter().cycle().take(entries).enumerate() {
            unsafe { groups.add(index).write(Group {
                local: Queue::default(), mobile: Queue::default(), service: 0, shares: weight,
            }) };
        }
        Some(Self { _memory: memory, epoch, tasks, receipts, groups, classes,
            available: bytes, ..Self::default() })
    }

    fn running(&self, token: u64, owner: u32) -> Option<*mut Task> {
        self.tasks.get(token).filter(|&t| unsafe { matches!((*t).phase, Phase::Running(_)) && (*t).owner == owner })
    }

    fn group(&self, shard: u32, group: u32) -> *mut Group {
        unsafe { self.groups.add(shard as usize * self.classes as usize + group as usize) }
    }

    fn enqueue(&self, rt: &Runtime, t: *mut Task, destination: u32) {
        unsafe {
            let task = &mut *t;
            task.phase = Phase::Queued;
            let g = &mut *self.group(destination, task.job.group);
            if g.local.head == 0 && g.mobile.head == 0 {
                g.service = g.service.max((*rt.slot(destination).queues.get()).floor);
            }
            let q = if task.job.flags & (LOCAL | RESUME) != 0 { &mut g.local } else { &mut g.mobile };
            task.prev = q.tail;
            task.next = 0;
            if let Some(tail) = self.tasks.get(q.tail) {
                (*tail).next = task.job.token;
            } else {
                q.head = task.job.token;
            }
            q.tail = task.job.token;
        }
    }

    // Choose the least served eligible group on the executing shard. Local
    // continuations never enter a thief's search, including resumed jobs.
    fn take(&mut self, rt: &Runtime, id: u32, victim: u32) -> Option<Descriptor> {
        let own = id == victim;
        let mut selected = None;
        let mut least = u64::MAX;
        for class in 0..self.classes {
            let g = unsafe { &*self.group(victim, class) };
            let service = unsafe { (*self.group(id, class)).service };
            let token = if !own { g.mobile.head } else if g.local.head != 0 { g.local.head } else { g.mobile.tail };
            if token != 0 && (selected.is_none() || service < least) {
                least = service;
                selected = Some(token);
            }
        }
        let token = selected?;
        unsafe {
            let task = &mut *self.tasks.get(token)?;
            let g = &mut *self.group(victim, task.job.group);
            let q = if task.job.flags & (LOCAL | RESUME) != 0 {
                &mut g.local
            } else {
                self.mobile -= 1;
                &mut g.mobile
            };
            if let Some(prev) = self.tasks.get(task.prev) { (*prev).next = task.next } else { q.head = task.next }
            if let Some(next) = self.tasks.get(task.next) { (*next).prev = task.prev } else { q.tail = task.prev }
            task.phase = Phase::Running(Wake::Quiet);
            task.owner = id;
            let worker = &mut *rt.slot(id).queues.get();
            worker.active = token;
            if let Some(active) = idris_rt_reactor_activity().as_mut() {
                active.task = token;
                worker.waiting_futures -= task.futures;
                active.live = core::mem::take(&mut task.futures);
            }
            if self.classes > 1 {
                worker.floor = worker.floor.max(least);
                worker.started = cpu_time();
            }
            let mut job = task.job;
            if self.cancelling { job.flags |= CANCEL; }
            Some(job)
        }
    }

    fn leave(&self, rt: &Runtime, task: &mut Task) {
        let worker = unsafe { &mut *rt.slot(task.owner).queues.get() };
        worker.active = 0;
        if let Some(active) = unsafe { idris_rt_reactor_activity().as_mut() } {
            task.futures = core::mem::take(&mut active.live);
            worker.waiting_futures += task.futures;
            active.task = 0;
        }
        if self.classes > 1 {
            let g = unsafe { &mut *self.group(task.owner, task.job.group) };
            let used = cpu_time().saturating_sub(worker.started).max(1);
            let charge = used.saturating_mul(1 << 16).checked_div(u64::from(g.shares)).unwrap_or(0);
            g.service = g.service.max(worker.floor).saturating_add(charge.max(1));
        }
    }

    fn resume(&self, rt: &Runtime, task: *mut Task) {
        unsafe {
            (*task).job.flags |= RESUME;
            self.enqueue(rt, task, (*task).owner);
        }
        rt.notify_worker(unsafe { (*task).owner });
    }

    // A continuation may hold the only right to repay a loan. Wait for
    // child publication here, and require all loans back at publication.
    fn resume_after_children(&self, rt: &Runtime, task: *mut Task) {
        if unsafe { (*task).phase == Phase::JoiningChildren && (*task).children == 0 } {
            self.resume(rt, task);
        }
    }
}

unsafe fn here<'a>(h: *mut Shard) -> Option<(&'a Runtime, u32)> {
    let shard = unsafe { h.as_ref() }?;
    let rt = unsafe { shard.rt.as_ref() }?;
    if matches!(rt.launch, super::Launch::Batch) || shard.id >= rt.count {
        return None;
    }
    let slot = rt.slot(shard.id);
    (slot.handle.get() == h && slot.here()).then_some((rt, shard.id))
}

fn acquire(rt: &Runtime) -> Option<Guard<'_, super::Dispatch>> {
    let guard = rt.pool.0.lock();
    (guard.life == Life::Running && !matches!(rt.launch, super::Launch::Batch)).then_some(guard)
}

// A single reserved graph includes nested descendants. The joining shard
// owns release. No extra task credit is needed for a parent's continuation.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_reserve_groups(
    h: *mut Shard, tasks: u32, receipts: u32, bytes: u64, shares: *const u32, groups: u32,
) -> u64 {
    let Some((rt, 0)) = (unsafe { here(h) }) else { return 0 };
    if shares.is_null() { return 0; }
    let shares = unsafe { core::slice::from_raw_parts(shares, groups as usize) };
    let Some(mut state) = acquire(rt) else { return 0 };
    if !state.scope.closed() { return 0; }
    let Some(scope) = Scope::create(rt, tasks, receipts, bytes, shares) else { return 0 };
    if groups > 1 {
        for id in 0..rt.count {
            unsafe { (*rt.slot(id).queues.get()).floor = 0 };
        }
    }
    state.scope = scope;
    state.scope.epoch
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_reserve(h: *mut Shard, tasks: u32, receipts: u32, bytes: u64) -> u64 {
    unsafe { idris_rt_shard_reserve_groups(h, tasks, receipts, bytes, &1, 1) }
}

// A closed family of independent leaf jobs needs no queue links, result
// slots or per-task synchronization. Its owner retains the indexed storage
// until join. The compact description fits in the dispatch record.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_submit_all(
    h: *mut Shard, count: u64, family: u32, base: u64, stride: u64,
) -> u64 {
    if count == 0 || count == u64::MAX ||
        (count - 1).checked_mul(stride).and_then(|n| base.checked_add(n)).is_none() {
        return 0;
    }
    unsafe { submit_leaves(h, Leaves { count, family, payload: Payload::Slots { base, stride } }) }
}

pub(super) unsafe fn submit_ordinals(h: *mut Shard, count: u64, family: u32, scan: Ordinals) -> u64 {
    unsafe { submit_leaves(h, Leaves { count, family, payload: Payload::Ordinals(scan) }) }
}

unsafe fn submit_leaves(h: *mut Shard, leaves: Leaves) -> u64 {
    let Some((rt, 0)) = (unsafe { here(h) }) else { return 0 };
    let count = leaves.count;
    let Some(mut state) = acquire(rt) else { return 0 };
    if !state.scope.closed() { return 0; }
    let Some(epoch) = identities(1 + count) else { return 0 };
    let active = rt.prepare(count);
    state.scope = Scope {
        epoch, remaining: count, leaves,
        ..Scope::default()
    };
    // The submitting primary already runs. Only lanes with a nonempty
    // initial interval need an injected wake.
    for id in 1..active {
        rt.notify_worker(id);
    }
    epoch
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_submit(h: *mut Shard, epoch: u64, descriptor: *const Descriptor) -> u64 {
    let Some((rt, id)) = (unsafe { here(h) }) else { return 0 };
    let Some(&job) = (unsafe { descriptor.as_ref() }) else { return 0 };
    let Some(mut state) = acquire(rt) else { return 0 };
    let s = &mut state.scope;
    if epoch != s.epoch || s.cancelling || job.home >= rt.count || job.flags & !LOCAL != 0
        || job.group >= s.classes {
        return 0;
    }
    let parent = if job.parent == 0 {
        if id != 0 { return 0; }
        None
    } else {
        let Some(parent) = s.running(job.parent, id) else { return 0 };
        Some(parent)
    };
    let Some((token, task)) = s.tasks.issue(|token| Task {
        job: Descriptor { token, ..job }, phase: Phase::Queued,
        owner: job.home, children: 0, loans: 0, futures: 0, prev: 0, next: 0,
    }) else { return 0 };
    if let Some(p) = parent { unsafe { (*p).children += 1 }; }
    s.remaining += 1;
    s.mobile += u32::from(job.flags & LOCAL == 0);
    s.enqueue(rt, task, job.home);
    if !rt.notify_worker(job.home) && job.flags & LOCAL == 0 {
        rt.slot(job.home).locality.peers(job.home, rt.count, |mut span| span.any(|i| rt.notify_worker(i)));
    }
    token
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_pull(h: *mut Shard, out: *mut Descriptor, wait: bool) -> bool {
    let Some((rt, id)) = (unsafe { here(h) }) else { return false };
    let slot = rt.slot(id);
    let claims = unsafe { &mut *slot.claims.get() };
    if out.is_null() || claims.active != 0 { return false; }
    // A managed worker may lend its current task to only one dispatcher.
    let active = unsafe { idris_rt_reactor_activity().as_ref() };
    if active.is_some_and(|a| a.task != 0) { return false; }
    // A pure dispatch must not poll an unrelated future of its caller.
    // Only join rights lent by this dispatch authorize a reactor turn.
    let local = active.filter(|_| unsafe { (*slot.queues.get()).waiting_futures != 0 })
        .and_then(|a| NonNull::new(a.endpoint.cast::<Progress>()));
    let mut reactor = local.filter(|endpoint| unsafe { (endpoint.as_ref().turn)(endpoint.as_ptr(), false) });
    if claims.epoch != 0 && let Some(job) = claims.next(rt, id) {
        unsafe { out.write(job) };
        return true;
    }
    let Some(mut state) = acquire(rt) else { return false };
    if unsafe { (*slot.queues.get()).active } != 0 { return false; }
    // All leaves in this loan have published. Join observes every worker's
    // preceding payload writes via the common gate. Once a lane and every
    // peer are drained the immutable batch cannot produce more jobs.
    if claims.charged != 0 {
        let s = &mut state.scope;
        claims.flush(s);
        if s.remaining == 0 && id != 0 { rt.notify_worker(0); }
    }
    while state.life == Life::Running {
        let s = &mut state.scope;
        if s.leaves.count != 0 {
            if s.remaining != 0 && claims.epoch != s.epoch {
                *claims = Claims { leaves: s.leaves, epoch: s.epoch, lane: id, ..Claims::default() };
                if let Payload::Ordinals(scan) = &mut claims.leaves.payload {
                    scan.minimum = claims.leaves.count + 1;
                }
                if let Some(job) = claims.next(rt, id) {
                    unsafe { out.write(job) };
                    return true;
                }
            }
            *claims = Claims::default();
            if id == 0 && s.remaining == 0 { return false; }
        } else if s.remaining != 0 {
            // A turn may retire the final pending operation. Its endpoint
            // still owns the completion even when there is no driver to park.
            if let Some(endpoint) = local {
                loop {
                    let done = unsafe { (endpoint.as_ref().completed)(endpoint.as_ptr(), s.epoch, s.tasks.issued) };
                    if done.task == 0 { break; }
                    let Some(task) = s.tasks.get(done.task) else { unsafe { libc::abort() } };
                    super::require(unsafe {
                        (*task).owner == id && (*task).phase == Phase::Suspended(endpoint, done.key)
                    });
                    s.resume(rt, task);
                }
            }
            let mut found = s.take(rt, id, id);
            if found.is_none() && s.mobile != 0 {
                slot.locality.peers(id, rt.count, |span| {
                    found = span.into_iter().find_map(|i| s.take(rt, id, i));
                    found.is_some()
                });
            }
            if let Some(job) = found {
                unsafe { out.write(job) };
                return true;
            }
        } else if id == 0 {
            return false;
        }
        if !wait { return false; }
        // Publish a wake destination before releasing the queue gate.
        // A driver retains a signal across the unlock-to-wait interval.
        if let Some(endpoint) = reactor {
            unsafe { *slot.parked.get() = Parked::Reactor(endpoint) };
            drop(state);
            if !unsafe { (endpoint.as_ref().turn)(endpoint.as_ptr(), true) } {
                reactor = None;
            }
            state = rt.pool.0.lock();
        } else {
            unsafe { *slot.parked.get() = Parked::Cpu };
            state.wait(&slot.runnable);
        }
        unsafe { *slot.parked.get() = Parked::Awake };
    }
    false
}

// An arm is installed before starting an asynchronous operation. A wake
// before suspension becomes one pending turn. A late wake must match both
// identities, even if the same task is already polling again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_arm(h: *mut Shard, token: u64) -> u64 {
    let Some((rt, id)) = (unsafe { here(h) }) else { return 0 };
    let Some(state) = acquire(rt) else { return 0 };
    let Some(t) = state.scope.running(token, id) else { return 0 };
    if state.scope.cancelling || unsafe { (*t).phase } != Phase::Running(Wake::Quiet) { return 0; }
    let Some(arm) = identities(1) else { return 0 };
    unsafe { (*t).phase = Phase::Running(Wake::Armed(arm)) };
    arm
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_wake(raw: *mut Runtime, token: u64, arm: u64) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    let Some(state) = acquire(rt) else { return false };
    let s = &state.scope;
    let Some(t) = s.tasks.get(token) else { return false };
    match unsafe { (*t).phase } {
        Phase::Waiting(key) if key == arm => s.resume(rt, t),
        Phase::Running(Wake::Armed(key)) if key == arm => unsafe { (*t).phase = Phase::Running(Wake::Fired(arm)) },
        _ => return false,
    }
    true
}

unsafe fn park(h: *mut Shard, token: u64, arm: Option<u64>) -> bool {
    let Some((rt, id)) = (unsafe { here(h) }) else { return false };
    let Some(state) = acquire(rt) else { return false };
    let s = &state.scope;
    let Some(t) = s.running(token, id) else { return false };
    let task = unsafe { &mut *t };
    match (arm, task.phase) {
        (None, Phase::Running(Wake::Quiet)) => {
            task.phase = Phase::JoiningChildren;
            s.leave(rt, task);
            s.resume_after_children(rt, t);
        }
        (Some(key), Phase::Running(wake)) if wake == Wake::Armed(key) || wake == Wake::Fired(key) => {
            task.phase = Phase::Waiting(key);
            s.leave(rt, task);
            if s.cancelling || wake == Wake::Fired(key) { s.resume(rt, t); }
        }
        _ => return false,
    }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_suspend(h: *mut Shard, token: u64, arm: u64) -> bool {
    unsafe { park(h, token, Some(arm)) }
}

// Transfer one task's wait to the pinned operation on its execution
// shard. Cancellation can win before registration. The terminal event
// still has to pass through this same owner's completion queue.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_await(h: *mut Shard, token: u64, key: u64) -> bool {
    let Some((rt, id)) = (unsafe { here(h) }) else { return false };
    let Some(active) = (unsafe { idris_rt_reactor_activity().as_ref() }) else { return false };
    let Some(endpoint) = NonNull::new(active.endpoint.cast::<Progress>()) else { return false };
    let Some(state) = acquire(rt) else { return false };
    let s = &state.scope;
    let Some(t) = s.running(token, id) else { return false };
    let task = unsafe { &mut *t };
    if task.phase != Phase::Running(Wake::Quiet) ||
        !unsafe { (endpoint.as_ref().watch)(endpoint.as_ptr(), token, key, s.cancelling) } {
        return false;
    }
    task.phase = Phase::Suspended(endpoint, key);
    s.leave(rt, task);
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_join_children(h: *mut Shard, token: u64) -> bool {
    unsafe { park(h, token, None) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_lend(h: *mut Shard, token: u64, bytes: u64) -> u64 {
    let Some((rt, id)) = (unsafe { here(h) }) else { return 0 };
    let Some(mut state) = acquire(rt) else { return 0 };
    let s = &mut state.scope;
    let Some(t) = s.running(token, id) else { return 0 };
    if s.cancelling || bytes > s.available { return 0; }
    let Some(task) = NonNull::new(t) else { return 0 };
    let Some((id, _)) = s.receipts.issue(|_| Some(Loan { task, bytes })) else { return 0 };
    s.available -= bytes;
    unsafe { (*t).loans += 1 };
    id
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_repay(raw: *mut Runtime, receipt: u64) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    let Some(mut state) = acquire(rt) else { return false };
    let s = &mut state.scope;
    let Some(slot) = s.receipts.get(receipt) else { return false };
    let Some(loan) = (unsafe { (*slot).take() }) else { return false };
    let t = loan.task.as_ptr();
    s.available += loan.bytes;
    unsafe { (*t).loans -= 1 };
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_abort(raw: *mut Runtime, epoch: u64) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    let Some(mut state) = acquire(rt) else { return false };
    let s = &mut state.scope;
    if s.closed() || s.epoch != epoch || s.cancelling || s.leaves.count != 0 { return false; }
    s.cancelling = true;
    for i in 0..s.tasks.issued {
        let task = unsafe { s.tasks.base.add(i as usize) };
        match unsafe { (*task).phase } {
            Phase::Suspended(owner, key) => unsafe { (owner.as_ref().cancel)((*task).job.token, key) },
            Phase::Waiting(_) => s.resume(rt, task),
            _ => (),
        }
    }
    rt.notify_workers();
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_cancel_requested(h: *mut Shard, token: u64) -> bool {
    let Some((rt, id)) = (unsafe { here(h) }) else { return false };
    let Some(state) = acquire(rt) else { return false };
    state.scope.cancelling && state.scope.running(token, id).is_some()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_publish(h: *mut Shard, token: u64, status: u32, result: u64) -> bool {
    let Some((rt, id)) = (unsafe { here(h) }) else { return false };
    let claims = unsafe { &mut *rt.slot(id).claims.get() };
    if claims.epoch != 0 {
        if claims.active != token || token == 0 || status != 0 || result != 0 { return false; }
        claims.publish(rt, id);
        return true;
    }
    let Some(mut state) = acquire(rt) else { return false };
    let s = &mut state.scope;
    let Some(t) = s.running(token, id) else { return false };
    let task = unsafe { &mut *t };
    if task.children != 0 || task.loans != 0 ||
        unsafe { idris_rt_reactor_activity().as_ref() }.is_some_and(|a| a.live != 0) {
        return false;
    }
    s.leave(rt, task);
    task.phase = Phase::Published { status, result };
    if let Some(parent) = s.tasks.get(task.job.parent) {
        unsafe { (*parent).children -= 1; }
        s.resume_after_children(rt, parent);
    }
    s.remaining -= 1;
    if s.remaining == 0 { rt.notify_worker(0); }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_result(raw: *mut Runtime, token: u64, status: *mut u32, result: *mut u64) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    let Some(state) = acquire(rt) else { return false };
    let Some(t) = state.scope.tasks.get(token) else { return false };
    let Phase::Published { status: code, result: value } = (unsafe { (*t).phase }) else { return false };
    if status.is_null() || result.is_null() { return false; }
    unsafe {
        status.write(code);
        result.write(value);
    }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_release(h: *mut Shard, epoch: u64) -> bool {
    unsafe { retire(h, epoch, None) }
}

pub(super) unsafe fn retire(h: *mut Shard, epoch: u64, minimum: Option<&mut u64>) -> bool {
    let Some((rt, 0)) = (unsafe { here(h) }) else { return false };
    let Some(mut state) = acquire(rt) else { return false };
    let s = &mut state.scope;
    if s.closed() || s.epoch != epoch || s.remaining != 0 { return false; }
    match (&s.leaves.payload, minimum) {
        (Payload::Ordinals(scan), Some(out)) => *out = scan.minimum,
        (Payload::Ordinals(_), None) | (_, Some(_)) => return false,
        (_, None) => (),
    }
    // No task or loan is outstanding and all observers passed through this
    // gate. Later notifications can carry only integer tickets.
    let retired = core::mem::take(s);
    drop(state);
    drop(retired);
    true
}
