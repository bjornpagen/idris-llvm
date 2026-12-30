// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Each attached shard owns a lazy driver, timers and a FIFO of ready
//! children. A foreign waker can only address a live key.
#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

#[path = "../abi.rs"]
pub mod abi;
mod platform;
mod progress;
mod queue;

use abi::{Action, Direction, Methods};
use core::{ptr, sync::atomic::{AtomicU64, Ordering}};
use platform::{Driver, Gate, fatal};
use progress::{Activity, Completion, Progress, idris_rt_reactor_activity};
use queue::{Links, Ring, Timers, LIVE, READY, ROUTE};

type IoResult<T> = Result<T, i32>;
const LONGEST: u64 = i32::MAX as u64 * 1_000_000;

#[repr(C)]
struct Endpoint { progress: Progress, owner: Gate<Owner> }

impl Endpoint {
    fn with<T>(&self, f: impl FnOnce(&mut Owner) -> T) -> T { self.owner.with(f) }
}

type Routes = Ring<ROUTE>;

unsafe extern "C" {
    fn idris_rt_allocate(bytes: usize) -> *mut u8;
    fn idris_rt_release(base: *mut u8);
    fn idris_rt_reactor_install(endpoint: *mut u8, finish: unsafe extern "C" fn());
}

#[derive(Clone, Copy, PartialEq)]
enum Phase { Running, Draining, Stopped, Ready }

impl Phase {
    fn cancel(&mut self) { if *self == Self::Running { *self = Self::Draining; } }
}

#[derive(Clone, Copy, PartialEq)]
enum Join { Owner, Task(u64), Suspended(u64) }

fn claimant() -> Join {
    match unsafe { (*idris_rt_reactor_activity()).task } {
        0 => Join::Owner,
        task => Join::Task(task),
    }
}

struct Slot {
    links: [Links; 3],
    endpoint: *const Endpoint,
    key: u64,
    op: *const u8,
    phase: Phase,
    join: Join,
    methods: &'static Methods,
    data: *mut u8,
    index: usize,
    at: u64,
}

#[derive(PartialEq)]
enum Drive { Idle, Busy, Polling(*mut Slot), Closing }

struct Owner {
    driver: Driver,
    live: Ring<LIVE>,
    pending: usize,
    ready: Ring<READY>,
    completed: Ring<READY>,
    timers: Timers,
    drive: Drive,
    sleeping: bool,
}

static ROUTES: [Gate<Routes>; 256] = [const { Gate::new(Routes::EMPTY) }; 256];
static LAST: AtomicU64 = AtomicU64::new(0);

fn route(key: u64) -> &'static Gate<Routes> { &ROUTES[key as usize % ROUTES.len()] }
fn local() -> *mut Endpoint {
    unsafe { idris_rt_reactor_activity().as_ref() }.map_or(ptr::null_mut(), |a| a.endpoint.cast())
}

fn with_local<T>(f: impl FnOnce(&mut Owner) -> IoResult<T>) -> IoResult<T> {
    unsafe { local().as_ref() }.ok_or(libc::ENOENT)?.with(f)
}

impl Owner {
    fn idle(&self) -> IoResult<()> {
        if self.drive == Drive::Idle { Ok(()) } else { Err(libc::EBUSY) }
    }
    fn notify(&mut self, slot: *mut Slot) {
        if matches!(unsafe { (*slot).phase }, Phase::Running | Phase::Draining) {
            self.ready.push(slot);
            if self.sleeping {
                self.sleeping = false;
                if self.driver.signal().is_err() { fatal() }
            }
        }
    }
    fn unschedule(&mut self, slot: *mut Slot) {
        self.ready.remove(slot);
        self.timers.remove(slot);
    }
    fn request(&mut self, slot: *mut Slot) {
        unsafe { (*slot).phase.cancel() }
        self.notify(slot);
    }
}

fn notify(key: u64, cancel: Option<*const u8>) -> IoResult<()> {
    route(key).with(|routes| unsafe {
        let slot = routes.find(key).ok_or(libc::ENOENT)?;
        (*(*slot).endpoint).with(|owner| {
            if let Some(op) = cancel {
                if (*slot).op != op { return Err(libc::EINVAL); }
                owner.request(slot);
            } else {
                owner.notify(slot);
            }
            Ok(())
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_wake(key: u64) { let _ = notify(key, None); }

fn start_owner() -> IoResult<*mut Endpoint> {
    let endpoint = local();
    if !endpoint.is_null() {
        unsafe { (*endpoint).with(|owner| owner.idle())? };
        return Ok(endpoint);
    }
    let driver = Driver::open()?;
    unsafe {
        let endpoint = idris_rt_allocate(size_of::<Endpoint>()).cast::<Endpoint>();
        endpoint.write(Endpoint {
            progress: Progress { turn, signal, watch, cancel, completed },
            owner: Gate::new(Owner {
                driver, live: Ring::EMPTY, pending: 0, ready: Ring::EMPTY,
                completed: Ring::EMPTY, timers: Timers::EMPTY, drive: Drive::Idle, sleeping: false,
            }),
        });
        idris_rt_reactor_install(endpoint.cast(), shutdown);
        Ok(endpoint)
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_start(
    op: *const u8, methods: *const Methods, source: *const u8, key: *mut u64,
) -> i32 {
    let methods = unsafe { &*methods };
    let Some(bytes) = size_of::<Slot>().checked_add(methods.alignment_mask)
        .and_then(|n| n.checked_add(methods.size)).filter(|n| *n <= isize::MAX as usize)
    else { return libc::EOVERFLOW; };
    let Ok(last) = LAST.try_update(Ordering::Relaxed, Ordering::Relaxed, |k| k.checked_add(1))
    else { return libc::EOVERFLOW; };
    let id = last + 1;
    let endpoint = match start_owner() { Ok(ep) => ep, Err(e) => return e };
    unsafe {
        let join = claimant();
        if let Join::Task(_) = join {
            let active: *mut Activity = idris_rt_reactor_activity();
            (*active).live += 1;
        }
        let slot = idris_rt_allocate(bytes).cast::<Slot>();
        let base = slot.add(1).cast::<u8>();
        let data = base.add(base.addr().wrapping_neg() & methods.alignment_mask);
        ptr::copy_nonoverlapping(source, data, methods.input);
        slot.write(Slot {
            links: [Links::EMPTY; 3], key: id, endpoint, op, methods, data,
            phase: Phase::Running, join, index: usize::MAX, at: 0,
        });
        (*endpoint).with(|owner| {
            owner.live.push(slot);
            owner.pending += 1;
            owner.ready.push(slot);
        });
        route(id).with(|routes| routes.push(slot));
        key.write(id);
    }
    0
}

#[inline(never)]
unsafe fn pass(endpoint: &Endpoint, count: usize) {
    for _ in 0..count {
        let (slot, poll) = endpoint.with(|owner| unsafe {
            let slot = owner.ready.head;
            owner.unschedule(slot);
            let running = (*slot).phase == Phase::Running;
            if running { owner.drive = Drive::Polling(slot); }
            (slot, running)
        });
        unsafe {
            let ready = poll && ((*slot).methods.poll)((*slot).data, (*slot).key);
            let cancel = endpoint.with(|owner| {
                owner.drive = Drive::Busy;
                let draining = match (*slot).phase {
                    Phase::Draining => Phase::Stopped,
                    _ if ready => Phase::Ready,
                    _ => return false,
                };
                owner.unschedule(slot);
                owner.pending -= 1;
                (*slot).phase = draining;
                if matches!((*slot).join, Join::Suspended(_)) { owner.completed.push(slot); }
                draining != Phase::Ready
            });
            if cancel { ((*slot).methods.destroy)((*slot).data, ready, ptr::null_mut()); }
        }
    }
}

unsafe extern "C" fn watch(raw: *const Progress, task: u64, key: u64, abort: bool) -> bool {
    route(key).with(|routes| unsafe {
        let Some(slot) = routes.find(key) else { return false };
        let endpoint = (*slot).endpoint;
        if !ptr::eq(raw, endpoint.cast()) { return false; }
        (*endpoint).with(|owner| {
            if owner.idle().is_err() || (*slot).join != Join::Task(task) { return false; }
            (*slot).join = Join::Suspended(task);
            if matches!((*slot).phase, Phase::Ready | Phase::Stopped) {
                owner.completed.push(slot);
            } else if abort {
                owner.request(slot);
            }
            true
        })
    })
}

unsafe extern "C" fn cancel(task: u64, key: u64) {
    route(key).with(|routes| unsafe {
        let Some(slot) = routes.find(key) else { fatal() };
        (*(*slot).endpoint).with(|owner| {
            if (*slot).join != Join::Suspended(task) { fatal() }
            owner.request(slot);
        });
    });
}

unsafe extern "C" fn completed(raw: *const Progress, epoch: u64, issued: u32) -> Completion {
    unsafe { &*raw.cast::<Endpoint>() }.with(|owner| unsafe {
        let mut slot = owner.completed.head;
        for _ in 0..owner.completed.len {
            let Join::Suspended(task) = (*slot).join else { fatal() };
            if task > epoch && task - epoch <= u64::from(issued) {
                owner.completed.remove(slot);
                (*slot).join = Join::Task(task);
                return Completion { task, key: (*slot).key };
            }
            slot = (*slot).links[READY].next;
        }
        Completion::default()
    })
}

unsafe extern "C" fn signal(raw: *const Progress) {
    if unsafe { &*raw.cast::<Endpoint>() }.with(|owner| owner.driver).signal().is_err() { fatal() }
}

fn wait_readiness(endpoint: &Endpoint, driver: Driver, deadline: Option<u64>, block: bool) {
    let clock = || platform::now().unwrap_or_else(|_| fatal());
    let event = loop {
        match driver.wait(if block { deadline.map(|at| at.saturating_sub(clock()).min(LONGEST)) } else { Some(0) }) {
            Ok(event) => break event,
            Err(libc::EINTR) => {}
            Err(_) => fatal(),
        }
    };
    let now = deadline.map_or(0, |_| clock());
    endpoint.with(|owner| {
        owner.sleeping = false;
        while let Some((at, slot)) = owner.timers.first() && at <= now {
            owner.timers.remove(slot);
            owner.notify(slot);
        }
    });
    if let Some(key) = event && key != 0 {
        route(key).with(|routes| {
            if let Some(slot) = routes.find(key) && ptr::eq(unsafe { (*slot).endpoint }, endpoint) {
                endpoint.with(|owner| owner.notify(slot));
            }
        });
    }
}

unsafe extern "C" fn turn(raw: *const Progress, park: bool) -> bool {
    let endpoint = unsafe { &*raw.cast::<Endpoint>() };
    let next = endpoint.with(|owner| {
        if owner.pending == 0 || owner.drive != Drive::Idle { return None; }
        owner.drive = Drive::Busy;
        owner.sleeping = park && owner.ready.len == 0;
        Some((owner.driver, owner.timers.first().map(|pair| pair.0), owner.sleeping))
    });
    let Some((driver, deadline, sleep)) = next else { return false };
    wait_readiness(endpoint, driver, deadline, sleep);
    let count = endpoint.with(|owner| usize::from(owner.ready.len != 0));
    unsafe { pass(endpoint, count) };
    endpoint.with(|owner| { owner.drive = Drive::Idle; owner.pending != 0 })
}

#[inline(always)]
unsafe fn drive(endpoint: &Endpoint, target: *mut Slot, block: bool) -> Phase {
    let mut defer_readiness = block;
    loop {
        let (phase, pending, driver, deadline) = endpoint.with(|owner| {
            let phase = unsafe { (*target).phase };
            let pending = owner.ready.len;
            owner.sleeping = phase == Phase::Running && pending == 0 && block;
            (phase, pending, owner.driver, owner.timers.first().map(|pair| pair.0))
        });
        if phase != Phase::Running { return phase; }
        if pending == 0 || !defer_readiness { wait_readiness(endpoint, driver, deadline, block && pending == 0); }
        let count = endpoint.with(|owner| owner.ready.len);
        unsafe { pass(endpoint, count) };
        if !block { return endpoint.with(|_| unsafe { (*target).phase }); }
        defer_readiness = false;
    }
}

#[inline(never)]
unsafe fn retire(endpoint: &Endpoint, slot: *mut Slot, phase: Phase, output: *mut u8) {
    unsafe {
        route((*slot).key).with(|routes| routes.remove(slot));
        endpoint.with(|owner| {
            owner.unschedule(slot);
            if matches!(phase, Phase::Running | Phase::Draining) { owner.pending -= 1; }
        });
        if phase != Phase::Stopped { ((*slot).methods.destroy)((*slot).data, phase == Phase::Ready, output); }
        endpoint.with(|owner| owner.live.remove(slot));
        match (*slot).join {
            Join::Owner => (),
            Join::Task(_) => (*idris_rt_reactor_activity()).live -= 1,
            Join::Suspended(_) => fatal(),
        }
        idris_rt_release(slot.cast());
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_discard(task: u64) -> bool {
    let active = unsafe { idris_rt_reactor_activity() };
    if active.is_null() || task == 0 || unsafe { (*active).task } != task { return false; }
    if unsafe { (*active).live } == 0 { return true; }
    let Some(endpoint) = (unsafe { local().as_ref() }) else { return false };
    let Some((mut slot, count)) = endpoint.with(|owner| {
        owner.idle().ok()?;
        owner.drive = Drive::Busy;
        Some((owner.live.head, owner.live.len))
    }) else { return false };
    for _ in 0..count {
        let (next, phase) = endpoint.with(|_| unsafe {
            ((*slot).links[LIVE].next, ((*slot).join == Join::Task(task)).then_some((*slot).phase))
        });
        if let Some(phase) = phase { unsafe { retire(endpoint, slot, phase, ptr::null_mut()) }; }
        slot = next;
    }
    endpoint.with(|owner| owner.drive = Drive::Idle);
    unsafe { (*active).live == 0 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_collect(
    op: *const u8, key: u64, action: Action, output: *mut u8,
) -> i32 {
    if action == Action::Request { return notify(key, Some(op)).err().map_or(0, |e| -e); }
    let here = local();
    let slot = match route(key).with(|routes| unsafe {
        let slot = routes.find(key).ok_or(libc::ENOENT)?;
        if (*slot).op != op { return Err(libc::EINVAL); }
        if !ptr::eq((*slot).endpoint, here) { return Err(libc::EPERM); }
        (*here).with(|owner| {
            owner.idle()?;
            if (*slot).join != claimant() { return Err(libc::EPERM); }
            owner.drive = Drive::Busy;
            if action == Action::Cancel { (*slot).phase.cancel(); }
            Ok(slot)
        })
    }) {
        Ok(slot) => slot,
        Err(error) => return -error,
    };
    let endpoint = unsafe { &*here };
    let phase = unsafe { drive(endpoint, slot, action == Action::Wait) };
    if phase != Phase::Running { unsafe { retire(endpoint, slot, phase, output) }; }
    endpoint.with(|owner| owner.drive = Drive::Idle);
    match phase {
        Phase::Running => 0,
        Phase::Ready => 1,
        Phase::Draining | Phase::Stopped => abi::CANCELLED,
    }
}

unsafe extern "C" fn shutdown() {
    let here = local();
    let endpoint = unsafe { &*here };
    while let Some((slot, phase)) = endpoint.with(|owner| {
        owner.drive = Drive::Closing;
        let slot = owner.live.head;
        if slot.is_null() { return None; }
        if unsafe { (*slot).join } != Join::Owner { fatal() }
        Some((slot, unsafe { (*slot).phase }))
    }) {
        unsafe { retire(endpoint, slot, phase, ptr::null_mut()) };
    }
    endpoint.with(|owner| { owner.timers.close(); owner.driver.close(); });
    unsafe { endpoint.owner.destroy(); idris_rt_release(here.cast()); }
}

fn arm(fd: i32, way: Direction, registration: &mut u64) -> IoResult<()> {
    if *registration == 0 {
        let (driver, key) = with_local(|owner| match owner.drive {
            Drive::Polling(slot) => Ok((owner.driver, unsafe { (*slot).key })),
            _ => Err(libc::EPERM),
        })?;
        driver.arm(fd, way, key)?;
        *registration = key;
    }
    Ok(())
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_timer(delay: u64, deadline: *mut u64) -> i32 {
    let now = match platform::now() { Ok(n) => n, Err(e) => return -e };
    let deadline = unsafe { &mut *deadline };
    if *deadline == 0 {
        let Some(at) = now.checked_add(delay) else { return -libc::EOVERFLOW };
        *deadline = at;
    }
    if *deadline <= now { return 1; }
    with_local(|owner| {
        let Drive::Polling(slot) = owner.drive else { return Err(libc::EPERM) };
        owner.timers.arm(slot, *deadline);
        Ok(0)
    }).unwrap_or_else(|e| -e)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_io(
    fd: i32, way: Direction, data: *mut u8, length: usize, registration: *mut u64,
) -> isize {
    if length == 0 { return 0; }
    match unsafe { platform::transfer(fd, way, data, length) } {
        Ok(n) => n,
        Err(libc::EAGAIN) => match arm(fd, way, unsafe { &mut *registration }) {
            Ok(()) => isize::MIN,
            Err(error) => -(error as isize),
        },
        Err(error) => -(error as isize),
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_connect(
    path: *const u8, n: usize, fd: *mut i32, key: *mut u64,
) -> i32 {
    let (path, fd) = (unsafe { core::slice::from_raw_parts(path, n) }, unsafe { &mut *fd });
    match platform::connect_local(path, fd) {
        Ok(true) => 1,
        Ok(false) => arm(*fd, Direction::Write, unsafe { &mut *key }).map_or_else(|e| -e, |_| 0),
        Err(error) => -error,
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_disarm(fd: i32, way: Direction, key: u64) {
    if let Ok(driver) = with_local(|owner| {
        if owner.live.find(key).is_some() { Ok(owner.driver) } else { Err(libc::ENOENT) }
    }) {
        match driver.disarm(fd, way) {
            Ok(()) | Err(libc::ENOENT) => {}
            Err(_) => fatal(),
        }
    }
}
