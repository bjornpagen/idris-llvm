// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{Direction, IoResult, cloexec, close, errno, retry};
use core::{mem, ptr};

#[derive(Clone, Copy)]
pub(crate) struct Driver(i32);

impl Direction {
    fn filter(self) -> i16 {
        match self {
            Self::Read => libc::EVFILT_READ,
            Self::Write => libc::EVFILT_WRITE,
        }
    }
}

impl Driver {
    pub(crate) fn open() -> IoResult<Self> {
        let this = Self(retry(|| unsafe { libc::kqueue() })?);
        let init = cloexec(this.0)
            .and_then(|()| this.change(0, libc::EVFILT_USER, libc::EV_ADD | libc::EV_CLEAR, 0, 0));
        if let Err(error) = init {
            this.close();
            return Err(error);
        }
        Ok(this)
    }

    pub(crate) fn close(self) {
        close(self.0);
    }

    fn change(self, fd: i32, filter: i16, flags: u16, fflags: u32, key: u64) -> IoResult<()> {
        let event = libc::kevent64_s {
            ident: fd as u64,
            filter,
            flags,
            fflags,
            data: 0,
            udata: key,
            ext: [0; 2],
        };
        retry(|| unsafe { libc::kevent64(self.0, &event, 1, ptr::null_mut(), 0, 0, ptr::null()) })?;
        Ok(())
    }

    pub(crate) fn signal(self) -> IoResult<()> {
        self.change(0, libc::EVFILT_USER, 0, libc::NOTE_TRIGGER, 0)
    }

    pub(crate) fn arm(self, fd: i32, way: Direction, key: u64) -> IoResult<()> {
        self.change(fd, way.filter(), libc::EV_ADD, 0, key)
    }

    pub(crate) fn disarm(self, fd: i32, way: Direction) -> IoResult<()> {
        self.change(fd, way.filter(), libc::EV_DELETE, 0, 0)
    }

    pub(crate) fn wait(self, ns: Option<u64>) -> IoResult<Option<u64>> {
        let timeout = ns.map(|n| libc::timespec {
            tv_sec: (n / 1_000_000_000) as i64,
            tv_nsec: (n % 1_000_000_000) as i64,
        });
        let mut event = mem::MaybeUninit::uninit();
        match unsafe {
            libc::kevent64(
                self.0,
                ptr::null(),
                0,
                event.as_mut_ptr(),
                1,
                0,
                timeout.as_ref().map_or(ptr::null(), ptr::from_ref),
            )
        } {
            -1 => Err(errno()),
            0 => Ok(None),
            _ => {
                let event = unsafe { event.assume_init() };
                if event.flags & libc::EV_ERROR != 0 {
                    return Err(event.data as i32);
                }
                Ok(Some(event.udata))
            }
        }
    }
}
