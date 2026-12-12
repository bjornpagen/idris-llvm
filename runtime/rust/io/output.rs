// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{BUFFER_SIZE, Str, end, platform, strings};
use core::{
    ptr,
    sync::atomic::{AtomicUsize, Ordering, compiler_fence},
};

static mut OUTPUT: [u8; BUFFER_SIZE] = [0; BUFFER_SIZE];
static PENDING: AtomicUsize = AtomicUsize::new(0);

pub(super) fn check_pipe(sent: Result<(), i32>) {
    if sent == Err(libc::EPIPE) {
        end::piped();
    }
}

pub(crate) unsafe fn write_pending() -> Result<(), i32> {
    // Withdraw the bytes before calling write, so an interrupted flush
    // cannot publish the same text twice.
    let n = PENDING.load(Ordering::Relaxed);
    PENDING.store(0, Ordering::Relaxed);
    compiler_fence(Ordering::SeqCst);
    unsafe { platform::write_all(libc::STDOUT_FILENO, (&raw const OUTPUT).cast(), n) }
}

pub(super) unsafe fn flush() {
    check_pipe(unsafe { write_pending() });
}

pub(crate) unsafe fn output_room(n: usize) -> *mut u8 {
    let at = PENDING.load(Ordering::Relaxed);
    let start = (&raw mut OUTPUT).cast::<u8>();
    if n <= BUFFER_SIZE - at {
        return unsafe { start.add(at) };
    }
    unsafe {
        flush();
    }
    start
}

pub(crate) unsafe fn output_written(n: usize) {
    let length = PENDING.load(Ordering::Relaxed) + n;
    compiler_fence(Ordering::Release);
    PENDING.store(length, Ordering::Relaxed);
}

pub(crate) unsafe fn put_output(p: *const u8, n: usize) {
    unsafe {
        let dst = output_room(n);
        if n > BUFFER_SIZE {
            check_pipe(platform::write_all(libc::STDOUT_FILENO, p, n));
        } else {
            ptr::copy_nonoverlapping(p, dst, n);
            output_written(n);
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_str(s: *const Str) {
    unsafe { put_output(Str::data(s), (*s).bytes) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_char(c: i32) {
    unsafe { output_written(strings::encode(c, output_room(4))) }
}
