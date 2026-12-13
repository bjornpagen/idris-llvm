// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Level-triggered readiness permits another attempt at the syscall. Only
//! the syscall itself determines EOF, bytes transferred, or socket failure.

use crate::{Direction, IoResult};
use core::{cell::UnsafeCell, mem::MaybeUninit};

#[cfg(target_os = "linux")]
mod epoll;
#[cfg(target_os = "linux")]
pub(super) use epoll::Driver;
#[cfg(target_os = "macos")]
mod kqueue;
#[cfg(target_os = "macos")]
pub(super) use kqueue::Driver;

pub(super) fn fatal() -> ! {
    unsafe { libc::abort() }
}

pub(super) struct Gate<T> {
    mutex: UnsafeCell<libc::pthread_mutex_t>,
    state: UnsafeCell<T>,
}

// Only the process owner dereferences the payload pointers. Other threads
// may see the notification endpoint and cancellation records under lock.
unsafe impl Sync for Gate<crate::Registry> {}

impl<T> Gate<T> {
    pub(super) const fn new(value: T) -> Self {
        Self {
            mutex: UnsafeCell::new(libc::PTHREAD_MUTEX_INITIALIZER),
            state: UnsafeCell::new(value),
        }
    }

    pub(super) fn with<R>(&self, action: impl FnOnce(&mut T) -> R) -> R {
        unsafe {
            if libc::pthread_mutex_lock(self.mutex.get()) != 0 {
                fatal()
            }
            let value = action(&mut *self.state.get());
            if libc::pthread_mutex_unlock(self.mutex.get()) != 0 {
                fatal()
            }
            value
        }
    }
}

pub(super) struct Thread(libc::pthread_t);

impl Thread {
    pub(super) fn current() -> Self {
        Self(unsafe { libc::pthread_self() })
    }
    pub(super) fn check(&self) -> IoResult<()> {
        if unsafe { libc::pthread_equal(self.0, libc::pthread_self()) } == 0 {
            return Err(libc::EPERM);
        }
        Ok(())
    }
}

fn errno() -> i32 {
    #[cfg(target_os = "linux")]
    unsafe {
        *libc::__errno_location()
    }
    #[cfg(target_os = "macos")]
    unsafe {
        *libc::__error()
    }
}

fn retry(mut operation: impl FnMut() -> i32) -> IoResult<i32> {
    loop {
        let value = operation();
        if value >= 0 {
            return Ok(value);
        }
        let error = errno();
        if error != libc::EINTR {
            return Err(error);
        }
    }
}

fn cloexec(fd: i32) -> IoResult<()> {
    retry(|| unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) })?;
    Ok(())
}

pub(super) fn now() -> IoResult<u64> {
    let mut value = MaybeUninit::uninit();
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, value.as_mut_ptr()) } != 0 {
        return Err(errno());
    }
    let t = unsafe { value.assume_init() };
    Ok(t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64)
}

pub(super) fn close(fd: i32) {
    unsafe {
        libc::close(fd);
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_close(fd: i32) {
    close(fd);
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_adopt(fd: i32) -> i32 {
    let configure = || {
        cloexec(fd)?;
        let flags = retry(|| unsafe { libc::fcntl(fd, libc::F_GETFL) })?;
        retry(|| unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) })?;
        Ok(())
    };
    configure().err().unwrap_or(0)
}

pub(super) unsafe fn transfer(fd: i32, way: Direction, p: *mut u8, n: usize) -> IoResult<isize> {
    loop {
        let n = unsafe {
            match way {
                Direction::Read => libc::recv(fd, p.cast(), n, 0),
                Direction::Write => libc::send(fd, p.cast(), n, libc::MSG_NOSIGNAL),
            }
        };
        if n >= 0 {
            return Ok(n);
        }
        let error = errno();
        if error != libc::EINTR {
            return Err(error);
        }
    }
}
