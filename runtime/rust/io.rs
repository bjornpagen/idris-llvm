// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! File handles and saved errors belong to the calling shard. Only the
//! process owner publishes standard output for its fault handler to flush.

use crate::{
    end, memory, platform, start,
    strings::{self, Str},
};
use alloc::vec::Vec;
use core::{ffi::{CStr, c_char}, ptr};

mod files;
mod handles;
mod streams;
pub(crate) use handles::{Table, release_handles};
use handles::{Slot, keep, new_slot, slot};
pub(crate) use streams::{output_room, output_written, put_output, write_pending};

pub(crate) const BUFFER_SIZE: usize = platform::PAGE;
const NONE: i64 = -1;

fn fail(code: i32) { unsafe { (*handles::table()).error = code }; }
fn saved_error() -> i32 { unsafe { (*handles::table()).error } }

fn saved<T>(result: Result<T, i32>) -> Option<T> {
    result.inspect_err(|&code| fail(code)).ok()
}

fn status(result: Result<(), i32>) -> i64 { if saved(result).is_some() { 0 } else { -1 } }

pub(super) unsafe fn c_text(text: *const Str) -> Vec<u8> {
    let mut out = unsafe { Str::as_bytes(text) }.to_vec();
    out.push(0);
    out
}

unsafe fn decoded(p: *const c_char) -> *const Str {
    let bytes = unsafe { CStr::from_ptr(p).to_bytes() };
    unsafe { strings::decode_utf8(bytes.as_ptr(), bytes.len()) }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_errno() -> i64 { saved_error() as i64 }

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_dir_entry_error(_: i64) -> i64 { saved_error() as i64 }

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_file_errno() -> i64 {
    match saved_error() {
        libc::ENOENT => 2,
        libc::EACCES => 3,
        libc::EEXIST => 4,
        code => code as i64 + 5,
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_strerror(code: i64) -> *const Str {
    unsafe { decoded(libc::strerror(code as i32)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_arg_count() -> i64 { unsafe { start::argument_count() } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_arg(index: i64) -> *const Str { unsafe { start::argument(index) } }

unsafe fn env_value(text: *const c_char) -> i64 {
    if text.is_null() { return NONE; }
    unsafe { keep(handles::ENV, decoded(text)); }
    handles::ENV
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_get(name: *const Str) -> i64 {
    unsafe { env_value(libc::getenv(c_text(name).as_ptr().cast())) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_pair(index: i64) -> i64 {
    unsafe { env_value(platform::environment_entry(index)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_set(name: *const Str, value: *const Str, overwrite: i64) -> i64 {
    unsafe { status(platform::status(libc::setenv(c_text(name).as_ptr().cast(), c_text(value).as_ptr().cast(), (overwrite != 0) as i32))) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_env_unset(name: *const Str) -> i64 {
    unsafe { status(platform::status(libc::unsetenv(c_text(name).as_ptr().cast()))) }
}

fn sleep_ts(tv_sec: i64, tv_nsec: i64) {
    let d = libc::timespec { tv_sec, tv_nsec };
    status(platform::status(unsafe { libc::nanosleep(&d, ptr::null_mut()) }));
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_sleep(seconds: i64) { sleep_ts(seconds, 0); }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_usleep(micros: i64) { sleep_ts(micros / 1_000_000, micros % 1_000_000 * 1000); }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_time() -> i64 { unsafe { libc::time(ptr::null_mut()) } }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_pid() -> i64 { unsafe { libc::getpid() as i64 } }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_n_processors() -> i64 { unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_term_raw() -> i64 { status(unsafe { platform::raw_mode() }) }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_term_reset() { unsafe { platform::restore_mode() } }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_term_cols() -> i64 { platform::terminal_size().0 }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_term_lines() -> i64 { platform::terminal_size().1 }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_setup_term() {}

fn reading(clock: libc::clockid_t) -> i64 {
    let Some((s, ns)) = saved(platform::clock(clock)) else { return -1 };
    s.checked_mul(1_000_000_000).and_then(|v| v.checked_add(ns)).filter(|&v| v >= 0).unwrap_or(-1)
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_monotonic() -> i64 { reading(libc::CLOCK_MONOTONIC) }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_utc() -> i64 { reading(libc::CLOCK_REALTIME) }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_process() -> i64 { reading(libc::CLOCK_PROCESS_CPUTIME_ID) }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_thread() -> i64 { reading(libc::CLOCK_THREAD_CPUTIME_ID) }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_gc_none() -> i64 { -1 }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_valid(clk: i64) -> i64 { (clk >= 0) as i64 }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_sec(clk: i64) -> u64 { clk.div_euclid(1_000_000_000) as u64 }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_clock_nsec(clk: i64) -> u64 { clk.rem_euclid(1_000_000_000) as u64 }
