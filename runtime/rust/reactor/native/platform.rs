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
#[cfg(target_vendor = "apple")]
mod kqueue;
#[cfg(target_vendor = "apple")]
pub(super) use kqueue::Driver;

pub(super) fn fatal() -> ! {
    unsafe { libc::abort() }
}

pub(super) struct Gate<T> {
    mutex: UnsafeCell<libc::pthread_mutex_t>,
    state: UnsafeCell<T>,
}

// A route holds its endpoint live for the duration of a notification.
unsafe impl Sync for Gate<crate::Routes> {}
unsafe impl Sync for Gate<crate::Owner> {}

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

    pub(super) unsafe fn destroy(&self) {
        if unsafe { libc::pthread_mutex_destroy(self.mutex.get()) } != 0 {
            fatal()
        }
    }
}

fn errno() -> i32 {
    #[cfg(target_os = "linux")]
    unsafe {
        *libc::__errno_location()
    }
    #[cfg(target_vendor = "apple")]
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

/// A wake can come from a sibling timer before the socket is writable.
/// SO_ERROR alone cannot distinguish successful and unfinished connects.
pub(super) fn connect_local(path: &[u8], fd: &mut i32) -> IoResult<bool> {
    let mut addr: libc::sockaddr_un = unsafe { core::mem::zeroed() };
    if *fd >= 0 {
        let mut n = size_of_val(&addr) as libc::socklen_t;
        match retry(|| unsafe { libc::getpeername(*fd, (&raw mut addr).cast(), &mut n) }) {
            Ok(_) => return Ok(true),
            Err(libc::ENOTCONN) => (),
            Err(error) => return Err(error),
        }
        let mut code: i32 = 0;
        let mut n = size_of_val(&code) as libc::socklen_t;
        retry(|| unsafe {
            libc::getsockopt(
                *fd,
                libc::SOL_SOCKET,
                libc::SO_ERROR,
                (&raw mut code).cast(),
                &mut n,
            )
        })?;
        return if code == 0 { Ok(false) } else { Err(code) };
    }
    if path.len() >= addr.sun_path.len() {
        return Err(libc::ENAMETOOLONG);
    }
    if path.is_empty() {
        return Err(libc::EINVAL);
    }
    addr.sun_family = libc::AF_UNIX as _;
    for (dst, &byte) in addr.sun_path.iter_mut().zip(path) {
        if byte == 0 {
            return Err(libc::EINVAL);
        }
        *dst = byte as _;
    }
    let n =
        (core::mem::offset_of!(libc::sockaddr_un, sun_path) + path.len() + 1) as libc::socklen_t;
    #[cfg(target_vendor = "apple")]
    {
        addr.sun_len = n as u8;
        *fd = retry(|| unsafe { libc::socket(libc::AF_UNIX, libc::SOCK_STREAM, 0) })?;
        let code = idris_rt_reactor_adopt(*fd);
        if code != 0 {
            return Err(code);
        }
    }
    #[cfg(target_os = "linux")]
    {
        *fd = retry(|| unsafe {
            libc::socket(
                libc::AF_UNIX,
                libc::SOCK_STREAM | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC,
                0,
            )
        })?;
    }
    if unsafe { libc::connect(*fd, (&raw const addr).cast(), n) } == 0 {
        return Ok(true);
    }
    match errno() {
        libc::EINTR | libc::EINPROGRESS => Ok(false),
        error => Err(error),
    }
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
