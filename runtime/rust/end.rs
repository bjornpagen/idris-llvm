// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Diagnostics must also work before heap setup, on a fault stack, and
//! after memory exhaustion. Write borrowed bytes and stack digits directly.

use crate::{io, platform, start, strings::{Decimal, Str}};
use core::{ffi::{CStr, c_char}, slice};

#[repr(C)]
struct Text { length: u32 }

static mut NAME: &[u8] = b"";

pub(crate) unsafe fn name(p: *const u8, n: usize) {
    unsafe { NAME = if n == 0 { b"" } else { slice::from_raw_parts(p, n) }; }
}

fn write(bytes: &[u8]) {
    if !bytes.is_empty() { let _ = unsafe { platform::write_all(libc::STDERR_FILENO, bytes.as_ptr(), bytes.len()) }; }
}

fn number(d: Decimal) {
    let (mut buf, n) = ([0; 20], d.len);
    unsafe { d.write(buf.as_mut_ptr()); }
    write(&buf[..n]);
}

fn owns_output() -> bool {
    let ctx = platform::local::registered().cast::<crate::memory::Local>();
    !ctx.is_null() && unsafe { (*ctx).io.process }
}

fn flush() {
    if owns_output() { unsafe { let _ = io::write_pending(); io::release_handles(); } }
}

fn fatal() { write(unsafe { NAME }); write(b": fatal: "); }
fn status(code: i32) -> ! { write(b"\n"); unsafe { libc::_exit(code) } }
fn abort() -> ! { write(b"\n"); platform::raise_signal(libc::SIGABRT) }

pub(crate) fn exit(code: u8) -> ! { flush(); unsafe { libc::_exit(code as i32) } }

#[unsafe(no_mangle)]
extern "C" fn idris_rt_exit(code: u8) -> ! { exit(code) }

#[unsafe(export_name = "idris_rt_out_of_memory")]
pub(crate) extern "C" fn oom() -> ! { flush(); fatal(); write(b"out of memory"); status(111) }

pub(crate) fn piped() -> ! { flush(); platform::raise_signal(libc::SIGPIPE) }

pub(crate) fn wrong_page(built: usize, actual: usize) -> ! {
    fatal();
    write(b"the runtime is built for a ");
    number(Decimal::unsigned(built as u64));
    write(b"-byte page, and this system has a ");
    number(Decimal::unsigned(actual as u64));
    write(b"-byte page");
    status(126)
}

pub(crate) fn missing_features(mut missing: u64) -> ! {
    fatal();
    write(b"this processor lacks");
    while missing != 0 {
        let bit = missing.trailing_zeros() as usize;
        if let Some(name) = start::cpu_name(bit) { write(b" "); write(name); }
        else { write(b" bit "); number(Decimal::unsigned(bit as u64)); }
        missing &= missing - 1;
    }
    write(b", which the program was compiled to use");
    status(126)
}

fn internal(message: &[u8]) {
    if owns_output() { let _ = unsafe { io::write_pending() }; }
    fatal();
    write(b"internal error: ");
    write(message);
}

fn fail_internal(prefix: &[u8], detail: &[u8]) -> ! { internal(prefix); write(detail); abort() }

pub(crate) fn stack_exhausted() -> ! {
    let _ = unsafe { io::write_pending() };
    fatal();
    write(b"internal error: the stack is exhausted");
    abort()
}

#[cfg(idris_rt_checked)]
pub(crate) fn cells_leaked(n: u64) -> ! { internal(b"cells live at the end: "); number(Decimal::unsigned(n)); abort() }
#[cfg(idris_rt_checked)]
pub(crate) fn count_of_dead_cell() -> ! { fail_internal(b"a count operation on a cell that died", b"") }
#[cfg(idris_rt_checked)]
pub(crate) fn claimed_cell_referenced() -> ! { fail_internal(b"a cell freed by a claim of exclusivity is referenced elsewhere", b"") }
pub(crate) unsafe fn allocator_failed(message: *const c_char) -> ! { fail_internal(b"the allocator failed: ", unsafe { CStr::from_ptr(message).to_bytes() }) }
pub(crate) unsafe fn library_failed(message: *const c_char) -> ! { fail_internal(b"a library check failed: ", unsafe { CStr::from_ptr(message).to_bytes() }) }

fn cause(code: i32) {
    write(match code {
        0 => b"division by zero",
        1 => b"array index out of bounds",
        2 => b"string index out of range",
        3 => b"head of an empty string",
        4 => b"tail of an empty string",
        5 => b"a byte range outside the buffer",
        6 => b"cast of a non-finite Double",
        7 => b"a pointer read as a string holds none",
        8 => b"no clause matched",
        9 => b"a suspension forced itself",
        10 => b"exit status",
        11 => b"a premise no total definition proved does not hold",
        _ => unsafe { library_failed(c"invalid crash cause".as_ptr()) },
    })
}

pub(crate) fn crash_cause(code: i32) -> ! { flush(); fatal(); cause(code); status(1) }

unsafe fn site(place: *const Text) {
    flush();
    fatal();
    unsafe { write(slice::from_raw_parts(place.add(1).cast(), (*place).length as usize)); }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_crash_at(code: i32, place: *const Text) -> ! {
    unsafe { site(place); }
    cause(code);
    status(1)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_crash_operand_at(code: i32, value: i64, place: *const Text) -> ! {
    unsafe { site(place); }
    cause(code);
    write(b" ");
    number(Decimal::signed(value));
    write(if code == 10 { b" cannot be reported" } else { b" " });
    status(1)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_crash_message_at(message: *const Str, place: *const Text) -> ! {
    unsafe { site(place); write(Str::as_bytes(message)); }
    status(1)
}
