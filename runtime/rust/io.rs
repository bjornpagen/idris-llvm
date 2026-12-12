// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! The one executing Idris thread owns streams, handles and saved errno.
//! The fault handler may also flush published bytes on standard output.

use crate::{
    end, memory, platform, start,
    strings::{self, Str},
};
use core::{
    ffi::{CStr, c_char},
    ptr,
    sync::atomic::{AtomicI32, Ordering},
};

mod files;
mod handles;
mod output;
mod streams;
pub(crate) use handles::release_handles;
use handles::{Slot, keep, new_slot, slot};
pub(crate) use output::{output_room, output_written, put_output, write_pending};

pub(crate) const BUFFER_SIZE: usize = platform::PAGE;
const NONE: i64 = -1;
static ERRNO: AtomicI32 = AtomicI32::new(0);

fn fail(code: i32) {
    ERRNO.store(code, Ordering::Relaxed);
}

fn saved<T>(result: Result<T, i32>) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(code) => {
            fail(code);
            None
        }
    }
}

fn status(result: Result<(), i32>) -> i64 {
    if saved(result).is_some() { 0 } else { -1 }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_errno() -> i64 {
    ERRNO.load(Ordering::Relaxed) as i64
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_file_errno() -> i64 {
    match ERRNO.load(Ordering::Relaxed) {
        libc::ENOENT => 2,
        libc::EACCES => 3,
        libc::EEXIST => 4,
        code => code as i64 + 5,
    }
}

// A single fill is borrowed in place. Only a split line, a long read,
// a C string or a directory path needs a temporary block.
struct Gathered {
    data: *mut u8,
    len: usize,
    capacity: usize,
}

impl Gathered {
    fn new() -> Self {
        Self {
            data: ptr::null_mut(),
            len: 0,
            capacity: 0,
        }
    }

    fn room(&mut self, n: usize) -> *mut u8 {
        unsafe {
            if n > self.capacity - self.len {
                let Some(needed) = self.len.checked_add(n) else {
                    end::oom()
                };
                let grown = self.capacity.saturating_mul(2).max(needed);
                self.data = if self.data.is_null() {
                    memory::allocate(grown)
                } else {
                    memory::reallocate(self.data, grown)
                };
                self.capacity = memory::class_size(grown);
            }
            self.data.wrapping_add(self.len)
        }
    }

    unsafe fn c_text(text: *const Str) -> Self {
        let mut result = Self::new();
        unsafe {
            let n = (*text).bytes;
            let dst = result.room(n + 1);
            ptr::copy_nonoverlapping(Str::data(text), dst, n);
            *dst.add(n) = 0;
        }
        result
    }

    fn c(&self) -> *const c_char {
        self.data.cast()
    }
}

impl Drop for Gathered {
    fn drop(&mut self) {
        if !self.data.is_null() {
            unsafe { memory::release(self.data) }
        }
    }
}

unsafe fn decoded(p: *const c_char) -> *const Str {
    unsafe { strings::decode_utf8(p.cast(), CStr::from_ptr(p).to_bytes().len()) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_strerror(code: i64) -> *const Str {
    unsafe { decoded(platform::error_text(code as i32)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_arg_count() -> i64 {
    unsafe { start::argument_count() }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_arg(index: i64) -> *const Str {
    unsafe { start::argument(index) }
}

unsafe fn env_value(text: *const c_char) -> i64 {
    if text.is_null() {
        return NONE;
    }
    unsafe {
        keep(handles::ENV, decoded(text));
    }
    handles::ENV
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_get(name: *const Str) -> i64 {
    unsafe { env_value(platform::environment(Gathered::c_text(name).c())) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_pair(index: i64) -> i64 {
    unsafe { env_value(platform::environment_entry(index)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_set(
    name: *const Str,
    value: *const Str,
    overwrite: i64,
) -> i64 {
    unsafe {
        status(platform::set_environment(
            Gathered::c_text(name).c(),
            Gathered::c_text(value).c(),
            overwrite != 0,
        ))
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_unset(name: *const Str) -> i64 {
    unsafe { status(platform::unset_environment(Gathered::c_text(name).c())) }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_sleep(seconds: i64) {
    status(platform::sleep(seconds, 0));
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_usleep(micros: i64) {
    status(platform::sleep(
        micros / 1_000_000,
        micros % 1_000_000 * 1000,
    ));
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_time() -> i64 {
    platform::time()
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_pid() -> i64 {
    platform::pid()
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_n_processors() -> i64 {
    platform::processors()
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_term_raw() -> i64 {
    status(unsafe { platform::raw_mode() })
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_term_reset() {
    unsafe { platform::restore_mode() }
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_term_cols() -> i64 {
    platform::terminal_size().0
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_term_lines() -> i64 {
    platform::terminal_size().1
}

// The frontend recovers both fields by dividing the reading by a billion.
// Negative values are reserved for an unavailable clock.
fn reading(clock: libc::clockid_t) -> i64 {
    let Some((seconds, nanos)) = saved(platform::clock(clock)) else {
        return -1;
    };
    seconds
        .checked_mul(1_000_000_000)
        .and_then(|ns| ns.checked_add(nanos))
        .filter(|&ns| ns >= 0)
        .unwrap_or(-1)
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_monotonic() -> i64 {
    reading(libc::CLOCK_MONOTONIC)
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_utc() -> i64 {
    reading(libc::CLOCK_REALTIME)
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_process() -> i64 {
    reading(libc::CLOCK_PROCESS_CPUTIME_ID)
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_thread() -> i64 {
    reading(libc::CLOCK_THREAD_CPUTIME_ID)
}
