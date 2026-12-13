// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use crate::{
    Direction, Drive, Endpoint, IoResult, route, with_local,
    platform::{self, Driver},
};

// Absolute deadlines survive interrupts, early wakeups and epoll's bounded
// millisecond timeout. A timer is re-offered by every unfinished poll.
pub(super) fn wait(endpoint: &Endpoint, driver: Driver, deadline: Option<u64>, block: bool) -> IoResult<()> {
    let event = loop {
        let ns = match (block, deadline) {
            (false, _) => Some(0),
            (true, Some(at)) => match platform::now() {
                Ok(now) => Some(at.saturating_sub(now)),
                Err(error) => break Err(error),
            },
            (true, None) => None,
        };
        match driver.wait(ns) {
            Err(libc::EINTR) => continue,
            event => break event,
        }
    };
    let now = deadline.map(|_| platform::now()).transpose();
    endpoint.with(|owner| {
        owner.sleeping = false;
        if let Some(now) = now? {
            while let Some((at, slot)) = owner.timers.first() {
                if at > now {
                    break;
                }
                owner.timers.remove(slot);
                owner.notify(slot);
            }
        }
        Ok::<(), i32>(())
    })?;
    // A stale key cannot deliver a result. Only a fresh syscall on
    // the owned descriptor can complete a transfer.
    if let Some(key) = event? && key != 0 {
        route(key).with(|routes| {
            if let Some(slot) = routes.find(key)
                && core::ptr::eq(unsafe { (*slot).endpoint }, endpoint)
            {
                endpoint.with(|owner| owner.notify(slot));
            }
        });
    }
    Ok(())
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_timer(delay: u64, deadline: *mut u64) -> i32 {
    let now = match platform::now() {
        Ok(now) => now,
        Err(error) => return -error,
    };
    let deadline = unsafe { &mut *deadline };
    if *deadline == 0 {
        let Some(at) = now.checked_add(delay) else {
            return -libc::EOVERFLOW;
        };
        *deadline = at;
    }
    if *deadline <= now {
        return 1;
    }
    with_local(|owner| {
        let Drive::Polling(slot) = owner.drive else { return Err(libc::EPERM) };
        owner.timers.arm(slot, *deadline);
        Ok(0)
    }).unwrap_or_else(|error| -error)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_io(
    fd: i32,
    way: Direction,
    data: *mut u8,
    length: usize,
    registration: *mut u64,
) -> isize {
    if length == 0 {
        return 0;
    }
    match unsafe { platform::transfer(fd, way, data, length) } {
        Ok(n) => return n,
        Err(libc::EAGAIN) => {}
        Err(error) => return -(error as isize),
    }
    match arm(fd, way, unsafe { &mut *registration }) {
        Ok(()) => isize::MIN,
        Err(error) => -(error as isize),
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_connect(
    path: *const u8, n: usize, fd: *mut i32, key: *mut u64,
) -> i32 {
    let path = unsafe { core::slice::from_raw_parts(path, n) };
    let fd = unsafe { &mut *fd };
    match platform::connect_local(path, fd) {
        Ok(true) => 1,
        Ok(false) => arm(*fd, Direction::Write, unsafe { &mut *key }).map_or_else(|e| -e, |_| 0),
        Err(error) => -error,
    }
}

fn arm(fd: i32, way: Direction, registration: &mut u64) -> IoResult<()> {
    if *registration == 0 {
        let poller = with_local(|owner| match owner.drive {
            Drive::Polling(slot) => Ok((owner.driver, unsafe { (*slot).key })),
            _ => Err(libc::EPERM),
        });
        let (driver, key) = poller?;
        driver.arm(fd, way, key)?;
        *registration = key;
    }
    Ok(())
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_disarm(fd: i32, way: Direction, key: u64) {
    let driver = with_local(|owner| {
        if owner.live.find(key).is_some() { Ok(owner.driver) } else { Err(libc::ENOENT) }
    });
    if let Ok(driver) = driver {
        match driver.disarm(fd, way) {
            Ok(()) | Err(libc::ENOENT) => {}
            Err(_) => platform::fatal(),
        }
    }
}
