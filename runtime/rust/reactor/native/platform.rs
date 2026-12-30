// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Level-triggered readiness permits another attempt at the syscall. Only
//! the syscall itself determines EOF, bytes transferred, or socket failure.

use crate::{Direction, IoResult};
use core::{cell::UnsafeCell, mem::{self, MaybeUninit}, ptr};

pub(super) fn fatal() -> ! { unsafe { libc::abort() } }

pub(super) struct Gate<T> {
    mutex: UnsafeCell<libc::pthread_mutex_t>,
    state: UnsafeCell<T>,
}

unsafe impl Sync for Gate<crate::Routes> {}
unsafe impl Sync for Gate<crate::Owner> {}

impl<T> Gate<T> {
    pub(super) const fn new(value: T) -> Self {
        Self { mutex: UnsafeCell::new(libc::PTHREAD_MUTEX_INITIALIZER), state: UnsafeCell::new(value) }
    }
    pub(super) fn with<R>(&self, action: impl FnOnce(&mut T) -> R) -> R {
        unsafe {
            if libc::pthread_mutex_lock(self.mutex.get()) != 0 { fatal() }
            let value = action(&mut *self.state.get());
            if libc::pthread_mutex_unlock(self.mutex.get()) != 0 { fatal() }
            value
        }
    }
    pub(super) unsafe fn destroy(&self) {
        if unsafe { libc::pthread_mutex_destroy(self.mutex.get()) } != 0 { fatal() }
    }
}

#[path = "../../platform/sys.rs"]
mod sys;
pub(super) use sys::monotonic_ns as now;
use sys::{errno, retry};

fn cloexec(fd: i32) -> IoResult<()> {
    retry(|| unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) as isize }).map(|_| ())
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn idris_rt_reactor_close(fd: i32) { unsafe { libc::close(fd); } }

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_adopt(fd: i32) -> i32 {
    (|| {
        cloexec(fd)?;
        let flags = retry(|| unsafe { libc::fcntl(fd, libc::F_GETFL) as isize })? as i32;
        retry(|| unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) as isize }).map(|_| ())
    })().err().unwrap_or(0)
}

pub(super) fn connect_local(path: &[u8], fd: &mut i32) -> IoResult<bool> {
    let mut addr: libc::sockaddr_un = unsafe { mem::zeroed() };
    if *fd >= 0 {
        let mut n = size_of_val(&addr) as libc::socklen_t;
        match retry(|| unsafe { libc::getpeername(*fd, (&raw mut addr).cast(), &mut n) as isize }) {
            Ok(_) => return Ok(true),
            Err(libc::ENOTCONN) => (),
            Err(error) => return Err(error),
        }
        let (mut code, mut n) = (0i32, size_of::<i32>() as libc::socklen_t);
        retry(|| unsafe { libc::getsockopt(*fd, libc::SOL_SOCKET, libc::SO_ERROR, (&raw mut code).cast(), &mut n) as isize })?;
        return if code == 0 { Ok(false) } else { Err(code) };
    }
    if path.len() >= addr.sun_path.len() { return Err(libc::ENAMETOOLONG); }
    if path.is_empty() { return Err(libc::EINVAL); }
    addr.sun_family = libc::AF_UNIX as _;
    for (dst, &byte) in addr.sun_path.iter_mut().zip(path) {
        if byte == 0 { return Err(libc::EINVAL); }
        *dst = byte as _;
    }
    let n = (mem::offset_of!(libc::sockaddr_un, sun_path) + path.len() + 1) as libc::socklen_t;
    #[cfg(target_vendor = "apple")]
    {
        addr.sun_len = n as u8;
        *fd = retry(|| unsafe { libc::socket(libc::AF_UNIX, libc::SOCK_STREAM, 0) as isize })? as i32;
        match idris_rt_reactor_adopt(*fd) { 0 => {} code => return Err(code) }
    }
    #[cfg(target_os = "linux")]
    {
        *fd = retry(|| unsafe { libc::socket(libc::AF_UNIX, libc::SOCK_STREAM | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC, 0) as isize })? as i32;
    }
    if unsafe { libc::connect(*fd, (&raw const addr).cast(), n) } == 0 { return Ok(true); }
    match errno() {
        libc::EINTR | libc::EINPROGRESS => Ok(false),
        error => Err(error),
    }
}

pub(super) unsafe fn transfer(fd: i32, way: Direction, p: *mut u8, n: usize) -> IoResult<isize> {
    retry(|| unsafe { match way { Direction::Read => libc::recv(fd, p.cast(), n, 0), Direction::Write => libc::send(fd, p.cast(), n, libc::MSG_NOSIGNAL) } })
}

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
pub(super) struct Driver { queue: i32, bell: i32 }

#[cfg(target_os = "linux")]
impl Driver {
    pub(super) fn open() -> IoResult<Self> {
        let queue = retry(|| unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) as isize })? as i32;
        let bell = retry(|| unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) as isize })
            .inspect_err(|_| idris_rt_reactor_close(queue))? as i32;
        let this = Self { queue, bell };
        this.arm(bell, Direction::Read, 0).inspect_err(|_| this.close())?;
        Ok(this)
    }
    pub(super) fn close(self) { idris_rt_reactor_close(self.queue); idris_rt_reactor_close(self.bell); }
    pub(super) fn signal(self) -> IoResult<()> {
        match retry(|| unsafe { libc::eventfd_write(self.bell, 1) as isize }) { Ok(_) | Err(libc::EAGAIN) => Ok(()), Err(e) => Err(e) }
    }
    pub(super) fn arm(self, fd: i32, way: Direction, key: u64) -> IoResult<()> {
        let events = match way { Direction::Read => libc::EPOLLIN, Direction::Write => libc::EPOLLOUT } as u32;
        let mut event = libc::epoll_event { events, u64: key };
        retry(|| unsafe { libc::epoll_ctl(self.queue, libc::EPOLL_CTL_ADD, fd, &mut event) as isize }).map(|_| ())
    }
    pub(super) fn disarm(self, fd: i32, _: Direction) -> IoResult<()> {
        retry(|| unsafe { libc::epoll_ctl(self.queue, libc::EPOLL_CTL_DEL, fd, ptr::null_mut()) as isize }).map(|_| ())
    }
    pub(super) fn wait(self, ns: Option<u64>) -> IoResult<Option<u64>> {
        let mut event = MaybeUninit::uninit();
        match unsafe { libc::epoll_wait(self.queue, event.as_mut_ptr(), 1, ns.map_or(-1, |n| n.div_ceil(1_000_000) as i32)) } {
            -1 => Err(errno()),
            0 => Ok(None),
            _ => {
                let key = unsafe { event.assume_init().u64 };
                if key == 0 { let mut count = 0; retry(|| unsafe { libc::eventfd_read(self.bell, &mut count) as isize })?; }
                Ok(Some(key))
            }
        }
    }
}

#[cfg(target_vendor = "apple")]
#[derive(Clone, Copy)]
pub(super) struct Driver(i32);

#[cfg(target_vendor = "apple")]
impl Driver {
    pub(super) fn open() -> IoResult<Self> {
        let this = Self(retry(|| unsafe { libc::kqueue() as isize })? as i32);
        cloexec(this.0).and_then(|()| this.change(0, libc::EVFILT_USER, libc::EV_ADD | libc::EV_CLEAR, 0, 0))
            .inspect_err(|_| this.close())?;
        Ok(this)
    }
    pub(super) fn close(self) { idris_rt_reactor_close(self.0); }
    fn change(self, fd: i32, filter: i16, flags: u16, fflags: u32, key: u64) -> IoResult<()> {
        let event = libc::kevent64_s { ident: fd as u64, filter, flags, fflags, data: 0, udata: key, ext: [0; 2] };
        retry(|| unsafe { libc::kevent64(self.0, &event, 1, ptr::null_mut(), 0, 0, ptr::null()) as isize }).map(|_| ())
    }
    pub(super) fn signal(self) -> IoResult<()> { self.change(0, libc::EVFILT_USER, 0, libc::NOTE_TRIGGER, 0) }
    pub(super) fn arm(self, fd: i32, way: Direction, key: u64) -> IoResult<()> {
        self.change(fd, match way { Direction::Read => libc::EVFILT_READ, Direction::Write => libc::EVFILT_WRITE }, libc::EV_ADD, 0, key)
    }
    pub(super) fn disarm(self, fd: i32, way: Direction) -> IoResult<()> {
        self.change(fd, match way { Direction::Read => libc::EVFILT_READ, Direction::Write => libc::EVFILT_WRITE }, libc::EV_DELETE, 0, 0)
    }
    pub(super) fn wait(self, ns: Option<u64>) -> IoResult<Option<u64>> {
        let timeout = ns.map(|n| libc::timespec { tv_sec: (n / 1_000_000_000) as i64, tv_nsec: (n % 1_000_000_000) as i64 });
        let mut event = MaybeUninit::uninit();
        match unsafe { libc::kevent64(self.0, ptr::null(), 0, event.as_mut_ptr(), 1, 0, timeout.as_ref().map_or(ptr::null(), ptr::from_ref)) } {
            -1 => Err(errno()),
            0 => Ok(None),
            _ => {
                let event = unsafe { event.assume_init() };
                if event.flags & libc::EV_ERROR != 0 { Err(event.data as i32) } else { Ok(Some(event.udata)) }
            }
        }
    }
}
