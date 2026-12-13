// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! One program-thread parent owns the circular list of pinned children.
//! Only keyed cancellation and the static wake gate cross threads. Foreign
//! code never observes a payload, owns a reference or touches the allocator.
#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

#[path = "../abi.rs"]
pub mod abi;
mod platform;
mod readiness;

use abi::{Action, Direction, Methods};
use core::ptr;
use platform::{Driver, Gate, Thread, fatal};

type IoResult<T> = Result<T, i32>;

unsafe extern "C" {
    fn idris_rt_allocate(bytes: usize) -> *mut u8;
    fn idris_rt_release(base: *mut u8);
    fn idris_rt_reactor_cleanup(finish: unsafe extern "C" fn());
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Running,
    Cancelling,
    Cancelled,
    Ready,
}

struct Slot {
    next: *mut Slot,
    key: u64,
    op: *const u8,
    phase: Phase,
    methods: &'static Methods,
    data: *mut u8,
}

#[derive(PartialEq)]
enum Drive {
    Idle,
    Busy,
    Polling(u64),
    Closing,
}

enum Signal {
    Quiet,
    Dirty,
    Sleeping,
}

struct Owner {
    thread: Thread,
    driver: Driver,
    tail: *mut Slot,
    drive: Drive,
    signal: Signal,
    deadline: Option<u64>,
}

struct Registry {
    last: u64,
    owner: Option<Owner>,
}

static GATE: Gate<Registry> = Gate::new(Registry {
    last: 0,
    owner: None,
});

impl Registry {
    fn active(&mut self) -> IoResult<&mut Owner> {
        self.owner.as_mut().ok_or(libc::ENOENT)
    }
}

impl Owner {
    fn idle(&self) -> IoResult<()> {
        self.thread.check()?;
        if self.drive == Drive::Idle {
            Ok(())
        } else {
            Err(libc::EBUSY)
        }
    }

    fn notify(&mut self) {
        // Publication goes through the mutex even when signals coalesce.
        // A broken doorbell could strand the sole owner indefinitely.
        if matches!(self.signal, Signal::Sleeping) && self.driver.signal().is_err() {
            fatal()
        }
        self.signal = Signal::Dirty;
    }

    fn find(&self, key: u64) -> IoResult<*mut Slot> {
        let mut slot = self.tail;
        unsafe {
            loop {
                if (*slot).key == key {
                    return Ok(slot);
                }
                slot = (*slot).next;
                if slot == self.tail {
                    return Err(libc::ENOENT);
                }
            }
        }
    }

    fn insert(&mut self, slot: *mut Slot) {
        unsafe {
            (*slot).next = (*self.tail).next;
            (*self.tail).next = slot;
        }
        self.tail = slot;
        self.notify();
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_wake() {
    GATE.with(|g| {
        if let Some(owner) = &mut g.owner {
            owner.notify();
        }
    });
}

// Allocation and platform setup precede publication. An admission failure
// leaves the source value with the adapter. Retire identities before wrap.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_start(
    op: *const u8,
    methods: *const Methods,
    source: *const u8,
    key: *mut u64,
) -> i32 {
    let reserve = GATE.with(|g| {
        if let Some(owner) = &g.owner {
            owner.idle()?;
        }
        Ok::<_, i32>((
            g.last.checked_add(1).ok_or(libc::EOVERFLOW)?,
            g.owner.is_none(),
        ))
    });
    let (id, first) = match reserve {
        Ok(pair) => pair,
        Err(error) => return error,
    };
    let methods = unsafe { &*methods };
    let Some(bytes) = size_of::<Slot>()
        .checked_add(methods.alignment_mask)
        .and_then(|n| n.checked_add(methods.size))
        .filter(|n| *n <= isize::MAX as usize)
    else {
        return libc::EOVERFLOW;
    };
    let driver = if first {
        match Driver::open() {
            Ok(driver) => Some(driver),
            Err(error) => return error,
        }
    } else {
        None
    };
    unsafe {
        let slot = idris_rt_allocate(bytes).cast::<Slot>();
        let base = slot.add(1).cast::<u8>();
        let data = base.add(base.addr().wrapping_neg() & methods.alignment_mask);
        ptr::copy_nonoverlapping(source, data, methods.input);
        slot.write(Slot {
            next: slot,
            key: id,
            op,
            methods,
            data,
            phase: Phase::Running,
        });
        GATE.with(|g| {
            g.last = id;
            if let Some(driver) = driver {
                g.owner = Some(Owner {
                    thread: Thread::current(),
                    driver,
                    tail: slot,
                    drive: Drive::Idle,
                    signal: Signal::Dirty,
                    deadline: None,
                });
                idris_rt_reactor_cleanup(shutdown);
            } else if let Some(owner) = &mut g.owner {
                owner.insert(slot);
            }
        });
        key.write(id);
    }
    0
}

// Only the owner changes list links, and admission/retirement are excluded
// throughout a pass. Inspect the phase under lock on both sides of poll.
unsafe fn pass(first: *mut Slot) {
    let mut slot = first;
    loop {
        unsafe {
            let live = GATE.with(|g| {
                if (*slot).phase != Phase::Running {
                    return false;
                }
                if let Some(owner) = &mut g.owner {
                    owner.drive = Drive::Polling((*slot).key);
                }
                true
            });
            let ready = live && ((*slot).methods.poll)((*slot).data);
            let cancel = GATE.with(|g| {
                if let Some(owner) = &mut g.owner {
                    owner.drive = Drive::Busy;
                }
                if (*slot).phase == Phase::Cancelling {
                    return true;
                }
                if ready {
                    (*slot).phase = Phase::Ready;
                }
                false
            });
            if cancel {
                ((*slot).methods.destroy)((*slot).data, ready, ptr::null_mut());
                GATE.with(|_| (*slot).phase = Phase::Cancelled);
            }
            slot = (*slot).next;
        }
        if slot == first {
            return;
        }
    }
}

enum Turn {
    Poll(*mut Slot),
    Park(Driver, Option<u64>),
    Finished(Phase),
    Pending,
}

unsafe fn drive(target: *mut Slot, block: bool) -> IoResult<Phase> {
    let mut tried = false;
    loop {
        let turn = GATE.with(|g| {
            let owner = g.active()?;
            let phase = unsafe { (*target).phase };
            let turn = if phase != Phase::Running {
                Turn::Finished(phase)
            } else if tried && !block {
                Turn::Pending
            } else if matches!(owner.signal, Signal::Dirty) {
                // Clear before the pass. A wake during poll schedules another.
                owner.signal = Signal::Quiet;
                owner.deadline = None;
                owner.tail = unsafe { (*owner.tail).next };
                Turn::Poll(owner.tail)
            } else {
                owner.signal = Signal::Sleeping;
                Turn::Park(owner.driver, owner.deadline)
            };
            Ok::<_, i32>(turn)
        })?;
        match turn {
            Turn::Finished(phase) => return Ok(phase),
            Turn::Pending => return Ok(Phase::Running),
            Turn::Poll(first) => {
                unsafe { pass(first) };
                tried = true;
            }
            Turn::Park(driver, deadline) => {
                let ready = readiness::wait(driver, deadline, block)?;
                tried = !block && !ready;
            }
        }
    }
}

// The slot stays registered through destruction so its socket interests can
// be removed from the live driver. Only then detach, free and close.
unsafe fn retire(slot: *mut Slot, phase: Phase, output: *mut u8) {
    unsafe {
        if phase != Phase::Cancelled {
            ((*slot).methods.destroy)((*slot).data, phase == Phase::Ready, output);
        }
        let close = GATE.with(|g| {
            let owner = g.owner.as_mut()?;
            let next = (*slot).next;
            if slot == next {
                let driver = owner.driver;
                g.owner = None;
                return Some(driver);
            }
            let mut prev = owner.tail;
            while (*prev).next != slot {
                prev = (*prev).next;
            }
            (*prev).next = next;
            if owner.tail == slot {
                owner.tail = prev;
            }
            None
        });
        idris_rt_release(slot.cast());
        if let Some(driver) = close {
            driver.close();
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_step(
    op: *const u8,
    key: u64,
    action: Action,
    output: *mut u8,
) -> i32 {
    let acquire = GATE.with(|g| {
        let owner = g.active()?;
        let slot = owner.find(key)?;
        if unsafe { (*slot).op } != op {
            return Err(libc::EINVAL);
        }
        if action != Action::Request {
            owner.idle()?;
            owner.drive = Drive::Busy;
        }
        if matches!(action, Action::Cancel | Action::Request)
            && unsafe { (*slot).phase } == Phase::Running
        {
            unsafe { (*slot).phase = Phase::Cancelling };
            owner.notify();
        }
        Ok(slot)
    });
    let slot = match acquire {
        Ok(_) if action == Action::Request => return 0,
        Ok(slot) => slot,
        Err(error) => return -error,
    };
    let result = unsafe { drive(slot, action == Action::Wait) };
    let status = match result {
        Ok(Phase::Running) => 0,
        result => {
            let phase = result.unwrap_or(Phase::Cancelling);
            unsafe { retire(slot, phase, output) };
            match result {
                Ok(Phase::Ready) => 1,
                Err(error) => -error,
                _ if action == Action::Cancel => 0,
                _ => -libc::ECANCELED,
            }
        }
    };
    GATE.with(|g| {
        if let Some(owner) = &mut g.owner {
            owner.drive = Drive::Idle;
        }
    });
    status
}

unsafe extern "C" fn shutdown() {
    while let Some((slot, phase)) = GATE.with(|g| {
        let owner = g.owner.as_mut()?;
        owner.drive = Drive::Closing;
        let slot = unsafe { (*owner.tail).next };
        Some((slot, unsafe { (*slot).phase }))
    }) {
        unsafe { retire(slot, phase, ptr::null_mut()) };
    }
}
