// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{Direction, IoResult, close, errno, retry};
use core::{mem, ptr};

#[derive(Clone, Copy)]
pub(crate) struct Driver {
    queue: i32,
    bell: i32,
}

impl Driver {
    pub(crate) fn open() -> IoResult<Self> {
        let queue = retry(|| unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) })?;
        let bell = retry(|| unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) })
            .inspect_err(|_| close(queue))?;
        let this = Self { queue, bell };
        this.arm(bell, Direction::Read, 0)
            .inspect_err(|_| this.close())?;
        Ok(this)
    }

    pub(crate) fn close(self) {
        close(self.queue);
        close(self.bell);
    }

    pub(crate) fn signal(self) -> IoResult<()> {
        // A saturated nonblocking counter is already readable.
        match retry(|| unsafe { libc::eventfd_write(self.bell, 1) }) {
            Ok(_) | Err(libc::EAGAIN) => Ok(()),
            Err(error) => Err(error),
        }
    }

    pub(crate) fn arm(self, fd: i32, way: Direction, key: u64) -> IoResult<()> {
        let mask = match way {
            Direction::Read => libc::EPOLLIN,
            Direction::Write => libc::EPOLLOUT,
        };
        let mut event = libc::epoll_event {
            events: mask as u32,
            u64: key,
        };
        retry(|| unsafe { libc::epoll_ctl(self.queue, libc::EPOLL_CTL_ADD, fd, &mut event) })?;
        Ok(())
    }

    pub(crate) fn disarm(self, fd: i32, _: Direction) -> IoResult<()> {
        retry(|| unsafe { libc::epoll_ctl(self.queue, libc::EPOLL_CTL_DEL, fd, ptr::null_mut()) })?;
        Ok(())
    }

    pub(crate) fn wait(self, ns: Option<u64>) -> IoResult<Option<u64>> {
        let millis = ns.map_or(-1, |n| n.div_ceil(1_000_000).min(i32::MAX as u64) as i32);
        let mut event = mem::MaybeUninit::uninit();
        match unsafe { libc::epoll_wait(self.queue, event.as_mut_ptr(), 1, millis) } {
            -1 => Err(errno()),
            0 => Ok(None),
            _ => {
                let key = unsafe { event.assume_init().u64 };
                if key == 0 {
                    let mut count = 0;
                    retry(|| unsafe { libc::eventfd_read(self.bell, &mut count) })?;
                }
                Ok(Some(key))
            }
        }
    }
}
