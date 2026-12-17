// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! A descriptor has one offset and one buffer. Switching from a read
//! to a write returns read-ahead via lseek. On duplex pipes the offsets
//! are independent, so a direct write leaves unread bytes untouched.

use super::{
    BUFFER_SIZE, Gathered, Slot, fail, memory, output,
    platform::{self, OpenFile},
    slot,
};
use core::{
    mem::{self, MaybeUninit},
    ptr,
    sync::atomic::{AtomicBool, Ordering},
};

struct State {
    file: OpenFile,
    writing: bool,
    ended: bool,
    failed: bool,
    pos: usize,
    len: usize,
}

impl State {
    const fn new(file: OpenFile) -> Self {
        Self {
            file,
            writing: false,
            ended: false,
            failed: false,
            pos: 0,
            len: 0,
        }
    }
}

pub(super) struct Channel {
    state: State,
    data: MaybeUninit<[u8; BUFFER_SIZE]>,
}

static mut INPUT: Channel = Channel {
    state: State::new(OpenFile::STDIN),
    data: MaybeUninit::uninit(),
};

static OUTPUT_FAILED: AtomicBool = AtomicBool::new(false);
static ERROR_FAILED: AtomicBool = AtomicBool::new(false);

impl Channel {
    pub(super) unsafe fn open(file: OpenFile) -> *mut Self {
        unsafe {
            let channel = memory::allocate(mem::size_of::<Self>()).cast::<Self>();
            (&raw mut (*channel).state).write(State::new(file));
            channel
        }
    }

    pub(super) fn is_pipe(&self) -> bool {
        self.state.file.is_pipe()
    }

    pub(super) unsafe fn close(channel: *mut Self) -> Result<i32, i32> {
        unsafe {
            let result = (*channel).send_pending();
            let file = (&raw const (*channel).state.file).read();
            memory::release(channel.cast());
            result.and(file.close())
        }
    }

    fn data(&mut self) -> *mut u8 {
        self.data.as_mut_ptr().cast()
    }

    fn unread(&self) -> usize {
        if self.state.writing {
            0
        } else {
            self.state.len - self.state.pos
        }
    }

    fn send_pending(&mut self) -> Result<(), i32> {
        if !self.state.writing || self.state.len == 0 {
            return Ok(());
        }
        let n = mem::take(&mut self.state.len);
        unsafe { platform::write_all(self.state.file.fd, self.data(), n) }
    }

    unsafe fn write(&mut self, p: *const u8, n: usize) -> Result<(), i32> {
        if !self.state.file.access.writes() {
            return Err(libc::EBADF);
        }
        if !self.state.writing {
            let ahead = self.unread();
            if ahead != 0 && !platform::seek_back(self.state.file.fd, ahead) {
                return unsafe { platform::write_all(self.state.file.fd, p, n) };
            }
            self.state.writing = true;
            self.state.pos = 0;
            self.state.len = 0;
        }
        if n > BUFFER_SIZE - self.state.len {
            self.send_pending()?;
            if n >= BUFFER_SIZE {
                return unsafe { platform::write_all(self.state.file.fd, p, n) };
            }
        }
        unsafe {
            ptr::copy_nonoverlapping(p, self.data().add(self.state.len), n);
        }
        self.state.len += n;
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(super) enum Stream {
    Channel(*mut Channel),
    Output,
    Error,
    Closed,
}

// All calls on a Stream finish before its handle can be closed or
// reassigned. Never retain a reference to a channel across a flush which
// may end the program and release the whole table.
impl Stream {
    pub(super) unsafe fn of(handle: i64) -> Self {
        match unsafe { slot(handle) } {
            Slot::Input => Self::Channel(&raw mut INPUT),
            Slot::Output => Self::Output,
            Slot::Error => Self::Error,
            Slot::File(p) => Self::Channel(p),
            _ => {
                fail(libc::EBADF);
                Self::Closed
            }
        }
    }

    pub(super) unsafe fn fd(self) -> i32 {
        match self {
            Self::Channel(c) => unsafe { (*c).state.file.fd },
            Self::Output => libc::STDOUT_FILENO,
            Self::Error => libc::STDERR_FILENO,
            Self::Closed => -1,
        }
    }

    pub(super) unsafe fn failed(self) -> bool {
        match self {
            Self::Channel(c) => unsafe { (*c).state.failed },
            Self::Output => OUTPUT_FAILED.load(Ordering::Relaxed),
            Self::Error => ERROR_FAILED.load(Ordering::Relaxed),
            Self::Closed => true,
        }
    }

    pub(super) unsafe fn ended(self) -> bool {
        if let Self::Channel(c) = self {
            unsafe { (*c).state.ended }
        } else {
            false
        }
    }

    unsafe fn failure(self, code: i32) {
        match self {
            Self::Channel(c) => unsafe {
                (*c).state.failed = true;
            },
            Self::Output => OUTPUT_FAILED.store(true, Ordering::Relaxed),
            Self::Error => ERROR_FAILED.store(true, Ordering::Relaxed),
            Self::Closed => {}
        }
        fail(code);
    }

    unsafe fn sent(self, result: Result<(), i32>) -> bool {
        if let Err(code) = result {
            // A child may stop reading early. Keep its failure on this
            // stream so the caller can still wait for the child's status.
            if !matches!(self, Self::Channel(c) if unsafe { (*c).is_pipe() }) {
                output::check_pipe(result);
            }
            unsafe {
                self.failure(code);
            }
            return false;
        }
        true
    }

    pub(super) unsafe fn flush(self) -> bool {
        unsafe {
            match self {
                Self::Channel(c) => self.sent((*c).send_pending()),
                Self::Output => self.sent(output::write_pending()),
                Self::Error => true,
                Self::Closed => false,
            }
        }
    }

    pub(super) unsafe fn write(self, p: *const u8, n: usize) -> bool {
        unsafe {
            match self {
                Self::Channel(c) => self.sent((*c).write(p, n)),
                Self::Output => self.sent(output::write(p, n)),
                Self::Error => {
                    output::flush();
                    self.sent(platform::write_all(libc::STDERR_FILENO, p, n))
                }
                Self::Closed => false,
            }
        }
    }

    pub(super) unsafe fn poll(self) -> i64 {
        unsafe {
            match self {
                Self::Channel(c) if (*c).unread() != 0 => 1,
                Self::Closed => -1,
                _ => super::saved(platform::poll(self.fd())).unwrap_or(-1),
            }
        }
    }

    unsafe fn prepare(self) -> Result<*mut Channel, ()> {
        unsafe {
            let Self::Channel(c) = self else {
                fail(libc::EBADF);
                return Err(());
            };
            if !(*c).state.file.access.reads() {
                self.failure(libc::EBADF);
                return Err(());
            }
            if !self.flush() {
                return Err(());
            }
            output::flush();
            (*c).state.writing = false;
            (*c).state.pos = 0;
            (*c).state.len = 0;
            Ok(c)
        }
    }

    unsafe fn receive(c: *mut Channel, p: *mut u8, n: usize) -> Result<usize, ()> {
        unsafe {
            match platform::read_some((*c).state.file.fd, p, n) {
                Ok(n) => {
                    (*c).state.ended = n == 0;
                    Ok(n)
                }
                Err(e) => {
                    Self::Channel(c).failure(e);
                    Err(())
                }
            }
        }
    }

    // The returned span belongs to this channel until the next fill.
    pub(super) unsafe fn held(self) -> Result<(*const u8, usize), ()> {
        unsafe {
            let c = match self {
                Self::Channel(c) if (*c).unread() != 0 => c,
                _ => {
                    let c = self.prepare()?;
                    (*c).state.len = Self::receive(c, (*c).data(), BUFFER_SIZE)?;
                    c
                }
            };
            Ok(((*c).data().add((*c).state.pos), (*c).unread()))
        }
    }

    pub(super) unsafe fn consume(self, n: usize) {
        if let Self::Channel(c) = self {
            unsafe {
                (*c).state.pos += n;
            }
        }
    }

    pub(super) unsafe fn byte(self) -> Option<u8> {
        unsafe {
            let (p, n) = self.held().ok()?;
            if n == 0 {
                return None;
            }
            let byte = *p;
            self.consume(1);
            Some(byte)
        }
    }

    pub(super) unsafe fn read(self, p: *mut u8, n: usize) -> usize {
        let mut got = 0;
        unsafe {
            while got < n {
                let left = n - got;
                if left >= BUFFER_SIZE && !matches!(self,Self::Channel(c) if (*c).unread() != 0) {
                    let Ok(c) = self.prepare() else { break };
                    while got < n {
                        match Self::receive(c, p.add(got), n - got) {
                            Ok(0) | Err(()) => break,
                            Ok(step) => got += step,
                        }
                    }
                    break;
                }
                let Ok((bytes, available)) = self.held() else {
                    break;
                };
                if available == 0 {
                    break;
                }
                let step = left.min(available);
                ptr::copy_nonoverlapping(bytes, p.add(got), step);
                self.consume(step);
                got += step;
            }
        }
        got
    }

    // A complete line in the current fill never needs a temporary copy.
    // Skipping consumes the same spans but allocates nothing.
    pub(super) unsafe fn line<T>(
        self,
        skip: bool,
        take: impl FnOnce(*const u8, usize, Ending) -> T,
    ) -> T {
        let mut collected = Gathered::new();
        loop {
            unsafe {
                let chunk = self.held();
                let Ok((p, n @ 1..)) = chunk else {
                    let p = if collected.len == 0 {
                        b"".as_ptr()
                    } else {
                        collected.data
                    };
                    return take(
                        p,
                        collected.len,
                        if chunk.is_err() {
                            Ending::Failed
                        } else {
                            Ending::Eof
                        },
                    );
                };
                let lf = libc::memchr(p.cast(), b'\n' as i32, n).cast::<u8>();
                let width = if lf.is_null() {
                    n
                } else {
                    lf.offset_from_unsigned(p) + 1
                };
                self.consume(width);
                if !lf.is_null() && collected.len == 0 {
                    return take(p, width, Ending::Line);
                }
                if !skip {
                    ptr::copy_nonoverlapping(p, collected.room(width), width);
                    collected.len += width;
                }
                if !lf.is_null() {
                    return take(collected.data, collected.len, Ending::Line);
                }
            }
        }
    }
}

pub(super) enum Ending {
    Line,
    Eof,
    Failed,
}
