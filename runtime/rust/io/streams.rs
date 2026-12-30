// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{
    BUFFER_SIZE, Slot, Str, end, fail, memory,
    platform::{self, OpenFile},
    slot, strings,
};
use alloc::vec::Vec;
use core::{
    mem::{self, MaybeUninit},
    ptr, slice,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering, compiler_fence},
};

static mut OUTPUT: [u8; BUFFER_SIZE] = [0; BUFFER_SIZE];
static PENDING: AtomicUsize = AtomicUsize::new(0);

pub(super) fn check_pipe(sent: Result<(), i32>) {
    if sent == Err(libc::EPIPE) { end::piped(); }
}

pub(crate) unsafe fn write_pending() -> Result<(), i32> {
    let n = PENDING.load(Ordering::Relaxed);
    PENDING.store(0, Ordering::Relaxed);
    compiler_fence(Ordering::SeqCst);
    unsafe { platform::write_all(libc::STDOUT_FILENO, (&raw const OUTPUT).cast(), n) }
}

unsafe fn write_buffered(
    fd: i32, buf: *mut u8, at: usize, flush: impl FnOnce() -> Result<(), i32>, p: *const u8, n: usize,
) -> Result<usize, i32> {
    let dst = if n > BUFFER_SIZE - at {
        flush()?;
        if n >= BUFFER_SIZE { unsafe { platform::write_all(fd, p, n)? }; return Ok(0); }
        0
    } else {
        at
    };
    unsafe { ptr::copy_nonoverlapping(p, buf.add(dst), n); }
    Ok(n)
}

pub(super) unsafe fn flush_output() { let _ = unsafe { Stream::Output.flush() }; }

pub(crate) unsafe fn output_room(n: usize) -> *mut u8 {
    let (at, start) = (PENDING.load(Ordering::Relaxed), (&raw mut OUTPUT).cast::<u8>());
    if n <= BUFFER_SIZE - at { return unsafe { start.add(at) }; }
    unsafe { flush_output(); }
    start
}

pub(crate) unsafe fn output_written(n: usize) {
    let length = PENDING.load(Ordering::Relaxed) + n;
    compiler_fence(Ordering::Release);
    PENDING.store(length, Ordering::Relaxed);
}

pub(crate) unsafe fn put_output(p: *const u8, n: usize) { let _ = unsafe { Stream::Output.write(p, n) }; }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_str(s: *const Str) { unsafe { put_output(Str::data(s), (*s).bytes) } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_char(c: i32) {
    unsafe { output_written(strings::encode(c, output_room(4))) }
}

pub(super) struct Channel {
    pub(super) file: OpenFile,
    writing: bool,
    ended: bool,
    failed: bool,
    pos: usize,
    len: usize,
    data: MaybeUninit<[u8; BUFFER_SIZE]>,
}

static mut INPUT: Channel = Channel::new(OpenFile::STDIN);
static OUTPUT_FAILED: AtomicBool = AtomicBool::new(false);
static ERROR_FAILED: AtomicBool = AtomicBool::new(false);

impl Channel {
    const fn new(file: OpenFile) -> Self {
        Self { file, writing: false, ended: false, failed: false, pos: 0, len: 0, data: MaybeUninit::uninit() }
    }
    pub(super) unsafe fn open(file: OpenFile) -> *mut Self {
        unsafe {
            let c = memory::allocate(mem::size_of::<Self>()).cast::<Self>();
            (&raw mut (*c).file).write(file);
            ((*c).writing, (*c).ended, (*c).failed, (*c).pos, (*c).len) = (false, false, false, 0, 0);
            c
        }
    }
    pub(super) unsafe fn close(channel: *mut Self) -> Result<i32, i32> {
        unsafe {
            let (result, file) = ((*channel).send_pending(), (&raw const (*channel).file).read());
            memory::release(channel.cast());
            result.and(file.close())
        }
    }
    fn data(&mut self) -> *mut u8 { self.data.as_mut_ptr().cast() }
    fn unread(&self) -> usize { if self.writing { 0 } else { self.len - self.pos } }

    fn send_pending(&mut self) -> Result<(), i32> {
        if !self.writing || self.len == 0 { return Ok(()); }
        let n = mem::take(&mut self.len);
        unsafe { platform::write_all(self.file.fd, self.data(), n) }
    }

    unsafe fn write(&mut self, p: *const u8, n: usize) -> Result<(), i32> {
        if !self.file.access.writes() { return Err(libc::EBADF); }
        if !self.writing {
            let ahead = self.unread();
            if ahead != 0 && unsafe { libc::lseek(self.file.fd, -(ahead as i64), libc::SEEK_CUR) } == -1 {
                return unsafe { platform::write_all(self.file.fd, p, n) };
            }
            (self.writing, self.pos, self.len) = (true, 0, 0);
        }
        let (fd, buf, at) = (self.file.fd, self.data(), self.len);
        self.len += unsafe { write_buffered(fd, buf, at, || self.send_pending(), p, n)? };
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(super) enum Stream { Channel(*mut Channel), Output, Error, Closed }

impl Stream {
    pub(super) unsafe fn of(handle: i64) -> Self {
        match unsafe { slot(handle) } {
            Slot::Input => Self::Channel(&raw mut INPUT),
            Slot::Output => Self::Output,
            Slot::Error => Self::Error,
            Slot::File(p) => Self::Channel(p),
            _ => { fail(libc::EBADF); Self::Closed }
        }
    }

    pub(super) unsafe fn fd(self) -> i32 {
        match self { Self::Channel(c) => unsafe { (*c).file.fd }, Self::Output => libc::STDOUT_FILENO, Self::Error => libc::STDERR_FILENO, Self::Closed => -1 }
    }

    pub(super) unsafe fn failed(self) -> bool {
        match self { Self::Channel(c) => unsafe { (*c).failed }, Self::Output => OUTPUT_FAILED.load(Ordering::Relaxed), Self::Error => ERROR_FAILED.load(Ordering::Relaxed), Self::Closed => true }
    }

    pub(super) unsafe fn ended(self) -> bool { matches!(self, Self::Channel(c) if unsafe { (*c).ended }) }

    unsafe fn failure(self, code: i32) {
        match self {
            Self::Channel(c) => unsafe { (*c).failed = true; },
            Self::Output => OUTPUT_FAILED.store(true, Ordering::Relaxed),
            Self::Error => ERROR_FAILED.store(true, Ordering::Relaxed),
            Self::Closed => {}
        }
        fail(code);
    }

    unsafe fn sent(self, result: Result<(), i32>) -> bool {
        let Err(code) = result else { return true };
        if !matches!(self, Self::Channel(c) if unsafe { (*c).file.is_pipe() }) { check_pipe(result); }
        unsafe { self.failure(code); }
        false
    }

    pub(super) unsafe fn flush(self) -> bool {
        match self {
            Self::Channel(c) => unsafe { self.sent((*c).send_pending()) },
            Self::Output => unsafe { self.sent(write_pending()) },
            Self::Error => true,
            Self::Closed => false,
        }
    }

    pub(super) unsafe fn write(self, p: *const u8, n: usize) -> bool {
        unsafe {
            match self {
                Self::Channel(c) => self.sent((*c).write(p, n)),
                Self::Output => self.sent(write_buffered(libc::STDOUT_FILENO, (&raw mut OUTPUT).cast(), PENDING.load(Ordering::Relaxed), || write_pending(), p, n).map(|k| if k != 0 { output_written(k) })),
                Self::Error => { flush_output(); self.sent(platform::write_all(libc::STDERR_FILENO, p, n)) }
                Self::Closed => false,
            }
        }
    }

    pub(super) unsafe fn poll(self) -> i64 {
        match self {
            Self::Channel(c) if unsafe { (*c).unread() } != 0 => 1,
            Self::Closed => -1,
            _ => super::saved(platform::poll(unsafe { self.fd() })).unwrap_or(-1),
        }
    }

    unsafe fn prepare(self) -> Result<*mut Channel, ()> {
        unsafe {
            let Self::Channel(c) = self else { fail(libc::EBADF); return Err(()); };
            if !(*c).file.access.reads() { self.failure(libc::EBADF); return Err(()); }
            if !self.flush() { return Err(()); }
            flush_output();
            ((*c).writing, (*c).pos, (*c).len) = (false, 0, 0);
            Ok(c)
        }
    }

    unsafe fn receive(c: *mut Channel, p: *mut u8, n: usize) -> Result<usize, ()> {
        match unsafe { platform::read_some((*c).file.fd, p, n) } {
            Ok(n) => { unsafe { (*c).ended = n == 0; } Ok(n) }
            Err(e) => { unsafe { Self::Channel(c).failure(e); } Err(()) }
        }
    }

    pub(super) unsafe fn held(self) -> Result<(*mut Channel, *const u8, usize), ()> {
        unsafe {
            let c = match self {
                Self::Channel(c) if (*c).unread() != 0 => c,
                _ => { let c = self.prepare()?; (*c).len = Self::receive(c, (*c).data(), BUFFER_SIZE)?; c }
            };
            Ok((c, (*c).data().add((*c).pos), (*c).unread()))
        }
    }

    pub(super) unsafe fn byte(self) -> Option<u8> {
        let (c, p, 1..) = (unsafe { self.held().ok()? }) else { return None };
        unsafe { (*c).pos += 1; Some(*p) }
    }

    pub(super) unsafe fn read(self, p: *mut u8, n: usize) -> usize {
        let mut got = 0;
        unsafe {
            while got < n {
                let left = n - got;
                if left >= BUFFER_SIZE && !matches!(self, Self::Channel(c) if (*c).unread() != 0) {
                    let Ok(c) = self.prepare() else { break };
                    match Self::receive(c, p.add(got), left) { Ok(step @ 1..) => { got += step; continue; } _ => break }
                }
                let Ok((c, bytes, available @ 1..)) = self.held() else { break };
                let step = left.min(available);
                ptr::copy_nonoverlapping(bytes, p.add(got), step);
                (*c).pos += step;
                got += step;
            }
        }
        got
    }

    pub(super) unsafe fn line<T>(self, skip: bool, take: impl FnOnce(&[u8], Ending) -> T) -> T {
        let mut collected = Vec::new();
        loop {
            unsafe {
                let chunk = self.held();
                let Ok((c, p, n @ 1..)) = chunk else {
                    return take(&collected, if chunk.is_err() { Ending::Failed } else { Ending::Eof });
                };
                let lf = libc::memchr(p.cast(), b'\n' as i32, n).cast::<u8>();
                let width = if lf.is_null() { n } else { lf.offset_from_unsigned(p) + 1 };
                (*c).pos += width;
                let part = slice::from_raw_parts(p, width);
                if !lf.is_null() && collected.is_empty() { return take(part, Ending::Line); }
                if !skip { collected.extend_from_slice(part); }
                if !lf.is_null() { return take(&collected, Ending::Line); }
            }
        }
    }
}

pub(super) enum Ending { Line, Eof, Failed }
