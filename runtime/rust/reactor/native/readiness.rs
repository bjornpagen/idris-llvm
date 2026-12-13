// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use crate::{
    Direction, Drive, GATE, IoResult, Phase, Signal,
    platform::{self, Driver},
};

// Absolute deadlines survive interrupts, early wakeups and epoll's bounded
// millisecond timeout. A timer is re-offered by every unfinished poll.
pub(super) fn wait(driver: Driver, deadline: Option<u64>, block: bool) -> IoResult<bool> {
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
    let expired = deadline
        .map(|at| platform::now().map(|now| now >= at))
        .transpose();
    GATE.with(|g| {
        let owner = g.active()?;
        if matches!(owner.signal, Signal::Sleeping) {
            owner.signal = Signal::Quiet;
        }
        // A stale key cannot deliver a result. Only a fresh syscall on
        // the owned descriptor can complete a transfer.
        let socket = match event? {
            None | Some(0) => false,
            Some(key) => owner
                .find(key)
                .is_ok_and(|slot| unsafe { (*slot).phase == Phase::Running }),
        };
        if socket || expired?.unwrap_or(false) {
            owner.signal = Signal::Dirty;
        }
        Ok(matches!(owner.signal, Signal::Dirty))
    })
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
    GATE.with(|g| {
        let Ok(owner) = g.active() else {
            return -libc::ENOENT;
        };
        if owner.thread.check().is_err() || !matches!(owner.drive, Drive::Polling(_)) {
            return -libc::EPERM;
        }
        owner.deadline = Some(owner.deadline.map_or(*deadline, |old| old.min(*deadline)));
        0
    })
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
    let registration = unsafe { &mut *registration };
    if *registration == 0 {
        let poller = GATE.with(|g| {
            let owner = g.active()?;
            owner.thread.check()?;
            match owner.drive {
                Drive::Polling(key) => Ok((owner.driver, key)),
                _ => Err(libc::EPERM),
            }
        });
        let (driver, key) = match poller {
            Ok(context) => context,
            Err(error) => return -(error as isize),
        };
        // Level readiness includes changes between EAGAIN and registration.
        if let Err(error) = driver.arm(fd, way, key) {
            return -(error as isize);
        }
        *registration = key;
    }
    isize::MIN
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_disarm(fd: i32, way: Direction, key: u64) {
    let driver = GATE.with(|g| {
        let owner = g.active()?;
        owner.thread.check()?;
        owner.find(key)?;
        Ok::<_, i32>(owner.driver)
    });
    if let Ok(driver) = driver {
        match driver.disarm(fd, way) {
            Ok(()) | Err(libc::ENOENT) => {}
            Err(_) => platform::fatal(),
        }
    }
}
