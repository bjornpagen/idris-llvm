// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A generated worker pulls closed descriptors. The pool gate publishes
//! tasks, protects queue links and retires the whole reserved generation.

use super::{AtomicU64, Dispatch, Guard, Life, Mapping, Relaxed, Runtime, Shard, require};
use core::ptr::{self, NonNull};

#[path = "../reactor/native/progress.rs"]
mod progress;
use progress::{Progress, idris_rt_reactor_activity};

#[repr(u8)]
pub(super) enum Parked { Awake = 0, Cpu, Reactor(NonNull<Progress>) }

pub(super) const LOCAL: u32 = 1;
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

fn identities(count: u64) -> Option<u64> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.try_update(Relaxed, Relaxed, |n| n.checked_add(count)).ok()
}

#[derive(Clone, Copy, PartialEq)]
enum Phase { Queued, Running, Armed(u64), Fired(u64), Waiting(u64), Published(u32, u64) }

struct Task {
    job: Descriptor,
    phase: Phase,
    owner: u32,
    futures: usize,
    prev: *mut Task,
    next: *mut Task,
}

struct Queue { head: *mut Task, tail: *mut Task }

impl Queue {
    const EMPTY: Self = Self { head: ptr::null_mut(), tail: ptr::null_mut() };

    unsafe fn push(&mut self, t: *mut Task) {
        unsafe {
            (*t).prev = self.tail;
            (*t).next = ptr::null_mut();
            if !self.tail.is_null() { (*self.tail).next = t; } else { self.head = t; }
            self.tail = t;
        }
    }

    unsafe fn unlink(&mut self, t: *mut Task) {
        unsafe {
            let (prev, next) = ((*t).prev, (*t).next);
            if !prev.is_null() { (*prev).next = next; } else { self.head = next; }
            if !next.is_null() { (*next).prev = prev; } else { self.tail = prev; }
        }
    }
}

pub(super) struct Queues { active: u64, waiting_futures: usize, local: Queue, mobile: Queue }

#[derive(Clone, Copy, Default)]
struct Leaves { count: u64, base: u64, stride: u64, family: u32 }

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
        self.indices.start += 1;
        self.active = self.epoch + 1 + i;
        self.charged += 1;
        Some(Descriptor {
            token: self.active, parent: 0, input: self.leaves.base + i * self.leaves.stride,
            output: i, family: self.leaves.family, home: self.lane, flags: 0, group: 0,
        })
    }

    fn flush(&self, scope: &mut Scope) {
        require(self.epoch == scope.epoch && self.charged <= scope.remaining);
        scope.remaining -= self.charged;
    }
}

pub(super) struct Scope {
    _memory: Option<Mapping>,
    leaves: Leaves,
    epoch: u64,
    tasks: *mut Task,
    issued: u32,
    limit: u32,
    remaining: u64,
    mobile: u32,
}

impl Scope {
    pub(super) const EMPTY: Self = Self {
        _memory: None, leaves: Leaves { count: 0, base: 0, stride: 0, family: 0 }, epoch: 0,
        tasks: ptr::null_mut(), issued: 0, limit: 0, remaining: 0, mobile: 0,
    };
}

fn is_local(job: &Descriptor) -> bool { job.flags & (LOCAL | RESUME) != 0 }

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

    pub(super) fn notify_workers(&self) { for id in 0..self.count { self.notify_worker(id); } }
}

pub(super) fn scope_bytes() -> usize { size_of::<Task>() }

impl Scope {
    pub(super) fn closed(&self) -> bool { self.epoch == 0 }

    fn task(&self, token: u64) -> Option<*mut Task> {
        let i = token.checked_sub(self.epoch)?.checked_sub(1)?;
        (i < u64::from(self.issued)).then(|| unsafe { self.tasks.add(i as usize) })
    }

    fn running(&self, token: u64, owner: u32) -> Option<*mut Task> {
        self.task(token).filter(|&t| unsafe {
            matches!((*t).phase, Phase::Running | Phase::Armed(_) | Phase::Fired(_)) && (*t).owner == owner
        })
    }

    fn enqueue(&self, rt: &Runtime, t: *mut Task, dst: u32) {
        unsafe {
            (*t).phase = Phase::Queued;
            let qs = &mut *rt.slot(dst).queues.get();
            if is_local(&(*t).job) { qs.local.push(t); } else { qs.mobile.push(t); }
        }
    }

    fn take(&mut self, rt: &Runtime, id: u32, victim: u32) -> Option<Descriptor> {
        unsafe {
            let task = {
                let vq = &mut *rt.slot(victim).queues.get();
                let t = if id != victim { vq.mobile.head }
                    else if !vq.local.head.is_null() { vq.local.head }
                    else { vq.mobile.tail };
                if t.is_null() { return None; }
                if is_local(&(*t).job) { vq.local.unlink(t); } else { self.mobile -= 1; vq.mobile.unlink(t); }
                ((*t).phase, (*t).owner) = (Phase::Running, id);
                &mut *t
            };
            let worker = &mut *rt.slot(id).queues.get();
            worker.active = task.job.token;
            if let Some(active) = idris_rt_reactor_activity().as_mut() {
                active.task = task.job.token;
                worker.waiting_futures -= task.futures;
                active.live = core::mem::take(&mut task.futures);
            }
            Some(task.job)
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
    }

    fn resume(&self, rt: &Runtime, t: *mut Task) {
        unsafe {
            (*t).job.flags |= RESUME;
            self.enqueue(rt, t, (*t).owner);
            rt.notify_worker((*t).owner);
        }
    }
}

unsafe fn here<'a>(h: *mut Shard) -> Option<(&'a Runtime, u32)> {
    let shard = unsafe { h.as_ref() }?;
    let rt = unsafe { shard.rt.as_ref() }?;
    if matches!(rt.launch, super::Launch::Batch) || shard.id >= rt.count { return None; }
    let slot = rt.slot(shard.id);
    (slot.handle.get() == h && slot.here()).then_some((rt, shard.id))
}

fn acquire(rt: &Runtime) -> Option<Guard<'_, Dispatch>> {
    let guard = rt.pool.0.lock();
    (guard.life == Life::Running).then_some(guard)
}

unsafe fn enter<'a>(h: *mut Shard) -> Option<(&'a Runtime, u32, Guard<'a, Dispatch>)> {
    let (rt, id) = unsafe { here(h) }?;
    Some((rt, id, acquire(rt)?))
}

unsafe fn with_rt<'a>(raw: *mut Runtime) -> Option<(&'a Runtime, Guard<'a, Dispatch>)> {
    let rt = unsafe { raw.as_ref() }.filter(|rt| !matches!(rt.launch, super::Launch::Batch))?;
    Some((rt, acquire(rt)?))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_reserve(h: *mut Shard, tasks: u32, _receipts: u32, _bytes: u64) -> u64 {
    let Some((rt, 0, mut state)) = (unsafe { enter(h) }) else { return 0 };
    if !state.scope.closed() || tasks == 0 { return 0; }
    let Some(bytes) = (tasks as usize).checked_mul(size_of::<Task>()) else { return 0 };
    let memory = if bytes <= scope_bytes() { None } else { match Mapping::new(bytes) { Some(m) => Some(m), None => return 0 } };
    let Some(epoch) = identities(1 + u64::from(tasks)) else { return 0 };
    let base = memory.as_ref().map_or(rt.local_scope, |m| m.base.as_ptr()).cast();
    for id in 0..rt.count {
        let q = unsafe { &mut *rt.slot(id).queues.get() };
        (q.local, q.mobile) = (Queue::EMPTY, Queue::EMPTY);
    }
    state.scope = Scope { _memory: memory, epoch, tasks: base, limit: tasks, ..Scope::EMPTY };
    epoch
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_submit_all(
    h: *mut Shard, count: u64, family: u32, base: u64, stride: u64,
) -> u64 {
    if count == 0 || count == u64::MAX
        || (count - 1).checked_mul(stride).and_then(|n| base.checked_add(n)).is_none()
    {
        return 0;
    }
    let Some((rt, 0, mut state)) = (unsafe { enter(h) }) else { return 0 };
    if !state.scope.closed() { return 0; }
    let Some(epoch) = identities(1 + count) else { return 0 };
    let active = rt.prepare(count);
    state.scope = Scope { epoch, remaining: count, leaves: Leaves { count, family, base, stride }, ..Scope::EMPTY };
    for id in 1..active { rt.notify_worker(id); }
    epoch
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_submit(h: *mut Shard, epoch: u64, descriptor: *const Descriptor) -> u64 {
    let Some(&job) = (unsafe { descriptor.as_ref() }) else { return 0 };
    let Some((rt, 0, mut state)) = (unsafe { enter(h) }) else { return 0 };
    let s = &mut state.scope;
    if epoch != s.epoch || job.parent != 0 || job.group != 0 || job.home >= rt.count
        || job.flags & !LOCAL != 0 || s.issued == s.limit
    {
        return 0;
    }
    let token = s.epoch + 1 + u64::from(s.issued);
    let task = unsafe { s.tasks.add(s.issued as usize) };
    unsafe {
        task.write(Task {
            job: Descriptor { token, ..job }, phase: Phase::Queued, owner: job.home,
            futures: 0, prev: ptr::null_mut(), next: ptr::null_mut(),
        });
    }
    s.issued += 1;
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
    let active = unsafe { idris_rt_reactor_activity().as_ref() };
    if active.is_some_and(|a| a.task != 0) { return false; }
    let mut reactor = active.filter(|_| unsafe { (*slot.queues.get()).waiting_futures != 0 })
        .and_then(|a| NonNull::new(a.endpoint.cast::<Progress>()))
        .filter(|ep| unsafe { (ep.as_ref().turn)(ep.as_ptr(), false) });
    if claims.epoch != 0 && let Some(job) = claims.next(rt, id) { unsafe { out.write(job) }; return true; }
    let Some(mut state) = acquire(rt) else { return false };
    if unsafe { (*slot.queues.get()).active } != 0 { return false; }
    if claims.charged != 0 {
        claims.flush(&mut state.scope);
        if state.scope.remaining == 0 && id != 0 { rt.notify_worker(0); }
    }
    while state.life == Life::Running {
        let s = &mut state.scope;
        if s.leaves.count != 0 {
            if s.remaining != 0 && claims.epoch != s.epoch {
                *claims = Claims { leaves: s.leaves, epoch: s.epoch, lane: id, ..Claims::default() };
                if let Some(job) = claims.next(rt, id) { unsafe { out.write(job) }; return true; }
            }
            *claims = Claims::default();
            if id == 0 && s.remaining == 0 { return false; }
        } else if s.remaining != 0 {
            let mut found = s.take(rt, id, id);
            if found.is_none() && s.mobile != 0 {
                slot.locality.peers(id, rt.count, |span| {
                    found = span.into_iter().find_map(|i| s.take(rt, id, i));
                    found.is_some()
                });
            }
            if let Some(job) = found { unsafe { out.write(job) }; return true; }
        } else if id == 0 {
            return false;
        }
        if !wait { return false; }
        if let Some(endpoint) = reactor {
            unsafe { *slot.parked.get() = Parked::Reactor(endpoint) };
            drop(state);
            if !unsafe { (endpoint.as_ref().turn)(endpoint.as_ptr(), true) } { reactor = None; }
            state = rt.pool.0.lock();
        } else {
            unsafe { *slot.parked.get() = Parked::Cpu };
            state.wait(&slot.runnable);
        }
        unsafe { *slot.parked.get() = Parked::Awake };
    }
    false
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_arm(h: *mut Shard, token: u64) -> u64 {
    let Some((_, id, state)) = (unsafe { enter(h) }) else { return 0 };
    let Some(t) = state.scope.running(token, id) else { return 0 };
    if unsafe { (*t).phase } != Phase::Running { return 0; }
    let Some(arm) = identities(1) else { return 0 };
    unsafe { (*t).phase = Phase::Armed(arm) };
    arm
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_wake(raw: *mut Runtime, token: u64, arm: u64) -> bool {
    let Some((rt, state)) = (unsafe { with_rt(raw) }) else { return false };
    let Some(t) = state.scope.task(token) else { return false };
    match unsafe { (*t).phase } {
        Phase::Waiting(key) if key == arm => state.scope.resume(rt, t),
        Phase::Armed(key) if key == arm => unsafe { (*t).phase = Phase::Fired(arm) },
        _ => return false,
    }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_suspend(h: *mut Shard, token: u64, arm: u64) -> bool {
    let Some((rt, id, state)) = (unsafe { enter(h) }) else { return false };
    let Some(t) = state.scope.running(token, id) else { return false };
    let task = unsafe { &mut *t };
    let fired = match task.phase { Phase::Armed(k) if k == arm => false, Phase::Fired(k) if k == arm => true, _ => return false };
    task.phase = Phase::Waiting(arm);
    state.scope.leave(rt, task);
    if fired { state.scope.resume(rt, t); }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_publish(h: *mut Shard, token: u64, status: u32, result: u64) -> bool {
    let Some((rt, id)) = (unsafe { here(h) }) else { return false };
    let claims = unsafe { &mut *rt.slot(id).claims.get() };
    if claims.epoch != 0 {
        if claims.active != token || token == 0 || status != 0 || result != 0 { return false; }
        claims.active = 0;
        return true;
    }
    let Some(mut state) = acquire(rt) else { return false };
    let s = &mut state.scope;
    let Some(t) = s.running(token, id) else { return false };
    if unsafe { idris_rt_reactor_activity().as_ref() }.is_some_and(|a| a.live != 0) { return false; }
    let task = unsafe { &mut *t };
    s.leave(rt, task);
    task.phase = Phase::Published(status, result);
    s.remaining -= 1;
    if s.remaining == 0 { rt.notify_worker(0); }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_result(raw: *mut Runtime, token: u64, status: *mut u32, result: *mut u64) -> bool {
    let Some((_, state)) = (unsafe { with_rt(raw) }) else { return false };
    let Some(t) = state.scope.task(token) else { return false };
    let Phase::Published(code, value) = (unsafe { (*t).phase }) else { return false };
    if status.is_null() || result.is_null() { return false; }
    unsafe { status.write(code); result.write(value); }
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_release(h: *mut Shard, epoch: u64) -> bool {
    let Some((_, 0, mut state)) = (unsafe { enter(h) }) else { return false };
    let s = &mut state.scope;
    if s.closed() || s.epoch != epoch || s.remaining != 0 { return false; }
    let retired = core::mem::replace(s, Scope::EMPTY);
    drop(state);
    drop(retired);
    true
}
