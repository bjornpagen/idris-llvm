// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::abi::Direction;
use core::{
    future::{Future, poll_fn},
    task::Poll,
};

unsafe extern "C" {
    fn idris_rt_reactor_adopt(fd: i32) -> i32;
    fn idris_rt_reactor_connect(path: *const u8, n: usize, fd: *mut i32, key: *mut u64) -> i32;
    fn idris_rt_reactor_close(fd: i32);
    fn idris_rt_reactor_io(
        fd: i32,
        way: Direction,
        data: *mut u8,
        length: usize,
        key: *mut u64,
    ) -> isize;
    fn idris_rt_reactor_disarm(fd: i32, way: Direction, key: u64);
    fn idris_rt_reactor_timer(delay: u64, deadline: *mut u64) -> i32;
}

/// Exclusive socket ownership serializes interest changes with close.
pub struct Socket(i32);

impl Socket {
    /// Open a filesystem Unix stream. The socket and its write interest
    /// belong to the pending future, even before the first successful poll.
    #[inline]
    pub async fn connect_local(path: &[u8]) -> Result<Self, i32> {
        let mut socket = Self(-1);
        let mut interest = Interest {
            fd: -1,
            way: Direction::Write,
            key: 0,
        };
        poll_fn(|_| {
            let code = unsafe {
                idris_rt_reactor_connect(
                    path.as_ptr(),
                    path.len(),
                    &mut socket.0,
                    &mut interest.key,
                )
            };
            interest.fd = socket.0;
            match code {
                0 => Poll::Pending,
                1 => Poll::Ready(Ok(())),
                error => Poll::Ready(Err(-error)),
            }
        })
        .await?;
        Ok(socket)
    }

    /// # Safety
    /// Transfer exclusive ownership of a connected stream socket, even
    /// on failure. There must be no aliases to its open file description.
    #[inline]
    pub unsafe fn from_fd(fd: i32) -> Result<Self, i32> {
        let socket = Self(fd);
        match unsafe { idris_rt_reactor_adopt(fd) } {
            0 => Ok(socket),
            error => Err(error),
        }
    }

    #[inline]
    pub async fn recv(&mut self, data: &mut [u8]) -> Result<usize, i32> {
        self.transfer(Direction::Read, data.as_mut_ptr(), data.len())
            .await
    }

    #[inline]
    pub async fn send(&mut self, data: &[u8]) -> Result<usize, i32> {
        self.transfer(Direction::Write, data.as_ptr().cast_mut(), data.len())
            .await
    }

    #[inline]
    async fn transfer(
        &mut self,
        way: Direction,
        data: *mut u8,
        length: usize,
    ) -> Result<usize, i32> {
        let mut interest = Interest {
            fd: self.0,
            way,
            key: 0,
        };
        poll_fn(|_| {
            match unsafe { idris_rt_reactor_io(self.0, way, data, length, &mut interest.key) } {
                isize::MIN => Poll::Pending,
                n if n < 0 => Poll::Ready(Err((-n) as i32)),
                n => Poll::Ready(Ok(n as usize)),
            }
        })
        .await
    }
}

impl Drop for Socket {
    #[inline]
    fn drop(&mut self) {
        if self.0 >= 0 {
            unsafe { idris_rt_reactor_close(self.0) }
        }
    }
}

struct Interest {
    fd: i32,
    way: Direction,
    key: u64,
}

impl Drop for Interest {
    #[inline]
    fn drop(&mut self) {
        if self.key != 0 {
            unsafe { idris_rt_reactor_disarm(self.fd, self.way, self.key) };
        }
    }
}

/// Contribute an absolute deadline to the owner's next park.
#[inline]
pub fn sleep_ns(delay: u64) -> impl Future<Output = Result<(), i32>> {
    let mut deadline = 0;
    poll_fn(
        move |_| match unsafe { idris_rt_reactor_timer(delay, &mut deadline) } {
            0 => Poll::Pending,
            1 => Poll::Ready(Ok(())),
            error => Poll::Ready(Err(-error)),
        },
    )
}
