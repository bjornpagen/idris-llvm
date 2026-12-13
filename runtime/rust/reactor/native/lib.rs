// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Each attached shard owns a lazy driver, timers and a FIFO of ready
//! children. A foreign waker can only address a live key. Route removal
//! waits for in-flight notifications before the owner destroys storage.
#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

#[path = "../abi.rs"]
pub mod abi;
mod platform;
mod queue;
mod readiness;

use abi::{Action, Direction, Methods};
use core::{ptr, sync::atomic::{AtomicU64, Ordering}};
use platform::{Driver, Gate, fatal};
use queue::{Links, Ring, Timers, LIVE, READY, ROUTE};

type IoResult<T> = Result<T, i32>;
type Endpoint = Gate<Owner>;
type Routes = Ring<ROUTE>;

unsafe extern "C" {
    fn idris_rt_allocate(bytes: usize) -> *mut u8;
    fn idris_rt_release(base: *mut u8);
    fn idris_rt_reactor_local() -> *mut u8;
    fn idris_rt_reactor_install(endpoint: *mut u8, finish: unsafe extern "C" fn());
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Running,
    Cancelling,
    Cancelled,
    Ready,
}

struct Slot {
    links: [Links; 3],
    endpoint: *const Endpoint,
    key: u64,
    op: *const u8,
    phase: Phase,
    methods: &'static Methods,
    data: *mut u8,
    index: usize,
    at: u64,
}

#[derive(PartialEq)]
enum Drive {
    Idle,
    Busy,
    Polling(*mut Slot),
    Closing,
}

struct Owner {
    driver: Driver,
    live: Ring<LIVE>,
    ready: Ring<READY>,
    timers: Timers,
    drive: Drive,
    sleeping: bool,
}

// Stripes spread concurrent notifications. Each chain grows with actual
// admissions. No shard count or outstanding-operation limit depends on it.
static ROUTES: [Gate<Routes>; 256] = [const { Gate::new(Routes::EMPTY) }; 256];
static LAST: AtomicU64 = AtomicU64::new(0);

fn route(key: u64) -> &'static Gate<Routes> {
    &ROUTES[key as usize % ROUTES.len()]
}

fn local() -> *mut Endpoint {
    unsafe { idris_rt_reactor_local().cast() }
}

// Only the attached thread can close its own endpoint. No reference
// obtained here may escape a call or cross a foreign destructor.
fn with_local<T>(f: impl FnOnce(&mut Owner) -> IoResult<T>) -> IoResult<T> {
    let endpoint = unsafe { local().as_ref() }.ok_or(libc::ENOENT)?;
    endpoint.with(f)
}

impl Owner {
    fn idle(&self) -> IoResult<()> {
        if self.drive == Drive::Idle {
            Ok(())
        } else {
            Err(libc::EBUSY)
        }
    }

    fn notify(&mut self, slot: *mut Slot) {
        if matches!(unsafe { (*slot).phase }, Phase::Running | Phase::Cancelling) {
            self.ready.push(slot);
            if self.sleeping {
                self.sleeping = false;
                if self.driver.signal().is_err() {
                    fatal()
                }
            }
        }
    }

    fn unschedule(&mut self, slot: *mut Slot) {
        self.ready.remove(slot);
        self.timers.remove(slot);
    }
}

// Take the route before the endpoint, never the reverse. Foreign callers
// can only request cancellation or enqueue a wake, never touch the future.
fn notify(key: u64, cancel: Option<*const u8>) -> IoResult<()> {
    route(key).with(|routes| unsafe {
        let slot = routes.find(key).ok_or(libc::ENOENT)?;
        (*(*slot).endpoint).with(|owner| {
            if let Some(op) = cancel {
                if (*slot).op != op {
                    return Err(libc::EINVAL);
                }
                if (*slot).phase == Phase::Running {
                    (*slot).phase = Phase::Cancelling;
                }
            }
            owner.notify(slot);
            Ok(())
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_wake(key: u64) {
    let _ = notify(key, None);
}

fn start_owner() -> IoResult<*mut Endpoint> {
    let endpoint = local();
    if !endpoint.is_null() {
        unsafe { (*endpoint).with(|owner| owner.idle())? };
        return Ok(endpoint);
    }
    let driver = Driver::open()?;
    unsafe {
        let endpoint = idris_rt_allocate(size_of::<Endpoint>()).cast::<Endpoint>();
        endpoint.write(Gate::new(Owner {
            driver,
            live: Ring::EMPTY,
            ready: Ring::EMPTY,
            timers: Timers::EMPTY,
            drive: Drive::Idle,
            sleeping: false,
        }));
        idris_rt_reactor_install(endpoint.cast(), shutdown);
        Ok(endpoint)
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_start(
    op: *const u8,
    methods: *const Methods,
    source: *const u8,
    key: *mut u64,
) -> i32 {
    let methods = unsafe { &*methods };
    let Some(bytes) = size_of::<Slot>()
        .checked_add(methods.alignment_mask)
        .and_then(|n| n.checked_add(methods.size))
        .filter(|n| *n <= isize::MAX as usize)
    else {
        return libc::EOVERFLOW;
    };
    let Ok(last) = LAST.try_update(Ordering::Relaxed, Ordering::Relaxed, |k| k.checked_add(1)) else {
        return libc::EOVERFLOW;
    };
    let id = last + 1;
    let endpoint = match start_owner() {
        Ok(endpoint) => endpoint,
        Err(error) => return error,
    };
    unsafe {
        let slot = idris_rt_allocate(bytes).cast::<Slot>();
        let base = slot.add(1).cast::<u8>();
        let data = base.add(base.addr().wrapping_neg() & methods.alignment_mask);
        ptr::copy_nonoverlapping(source, data, methods.input);
        slot.write(Slot {
            links: [Links::EMPTY; 3],
            key: id,
            endpoint,
            op,
            methods,
            data,
            phase: Phase::Running,
            index: usize::MAX,
            at: 0,
        });
        (*endpoint).with(|owner| {
            owner.live.push(slot);
            owner.ready.push(slot);
        });
        route(id).with(|routes| routes.push(slot));
        key.write(id);
    }
    0
}

// Poll each child admitted to this turn at most once. Reentrant wakes
// append at the tail. Never hold either lock during poll or drop.
#[inline(always)]
unsafe fn pass(endpoint: &Endpoint, count: usize) {
    for _ in 0..count {
        let (slot, poll) = endpoint.with(|owner| unsafe {
            let slot = owner.ready.head;
            owner.unschedule(slot);
            let running = (*slot).phase == Phase::Running;
            if running {
                owner.drive = Drive::Polling(slot);
            }
            (slot, running)
        });
        unsafe {
            let ready = poll && ((*slot).methods.poll)((*slot).data, (*slot).key);
            let cancel = endpoint.with(|owner| {
                owner.drive = Drive::Busy;
                if (*slot).phase == Phase::Cancelling {
                    owner.unschedule(slot);
                    (*slot).phase = Phase::Cancelled;
                    true
                } else {
                    if ready {
                        owner.unschedule(slot);
                        (*slot).phase = Phase::Ready;
                    }
                    false
                }
            });
            if cancel {
                ((*slot).methods.destroy)((*slot).data, ready, ptr::null_mut());
            }
        }
    }
}

#[inline(always)]
unsafe fn drive(endpoint: &Endpoint, target: *mut Slot, block: bool) -> IoResult<Phase> {
    let mut first = true;
    loop {
        let (phase, pending, driver, deadline) = endpoint.with(|owner| {
            let phase = unsafe { (*target).phase };
            let pending = owner.ready.len;
            owner.sleeping = phase == Phase::Running && pending == 0 && block;
            (phase, pending, owner.driver, owner.timers.first().map(|pair| pair.0))
        });
        if phase != Phase::Running {
            return Ok(phase);
        }
        // A continuously self-waking child cannot starve sockets or timers.
        if pending == 0 || !first {
            readiness::wait(endpoint, driver, deadline, block && pending == 0)?;
        }
        let count = endpoint.with(|owner| owner.ready.len);
        unsafe { pass(endpoint, count) };
        if !block {
            return Ok(endpoint.with(|_| unsafe { (*target).phase }));
        }
        first = false;
    }
}

// No new notification can find the slot after unlink. Keep its driver
// alive while the future disarms any remaining readiness interests.
#[inline(never)]
unsafe fn retire(endpoint: &Endpoint, slot: *mut Slot, phase: Phase, output: *mut u8) {
    unsafe {
        route((*slot).key).with(|routes| routes.remove(slot));
        endpoint.with(|owner| owner.unschedule(slot));
        if phase != Phase::Cancelled {
            ((*slot).methods.destroy)((*slot).data, phase == Phase::Ready, output);
        }
        endpoint.with(|owner| owner.live.remove(slot));
        idris_rt_release(slot.cast());
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_step(
    op: *const u8,
    key: u64,
    action: Action,
    output: *mut u8,
) -> i32 {
    if action == Action::Request {
        return notify(key, Some(op)).err().map_or(0, |error| -error);
    }
    let here = local();
    let acquire = route(key).with(|routes| unsafe {
        let slot = routes.find(key).ok_or(libc::ENOENT)?;
        if (*slot).op != op {
            return Err(libc::EINVAL);
        }
        if !ptr::eq((*slot).endpoint, here) {
            return Err(libc::EPERM);
        }
        (*here).with(|owner| {
            owner.idle()?;
            owner.drive = Drive::Busy;
            if action == Action::Cancel && (*slot).phase == Phase::Running {
                (*slot).phase = Phase::Cancelling;
            }
            Ok(slot)
        })
    });
    let slot = match acquire {
        Ok(slot) => slot,
        Err(error) => return -error,
    };
    let endpoint = unsafe { &*here };
    let result = unsafe { drive(endpoint, slot, action == Action::Wait) };
    let status = match result {
        Ok(Phase::Running) => 0,
        result => {
            let phase = result.unwrap_or(Phase::Cancelling);
            unsafe { retire(endpoint, slot, phase, output) };
            match result {
                Ok(Phase::Ready) => 1,
                Err(error) => -error,
                _ if action == Action::Cancel => 0,
                _ => -libc::ECANCELED,
            }
        }
    };
    endpoint.with(|owner| owner.drive = Drive::Idle);
    status
}

unsafe extern "C" fn shutdown() {
    let here = local();
    let endpoint = unsafe { &*here };
    while let Some((slot, phase)) = endpoint.with(|owner| {
        owner.drive = Drive::Closing;
        let slot = owner.live.head;
        if slot.is_null() { None } else { Some((slot, unsafe { (*slot).phase })) }
    }) {
        unsafe { retire(endpoint, slot, phase, ptr::null_mut()) };
    }
    endpoint.with(|owner| {
        owner.timers.close();
        owner.driver.close();
    });
    unsafe {
        endpoint.destroy();
        idris_rt_release(here.cast());
    }
}
