// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::status;
use core::{ffi::c_char, mem, ptr};

#[inline(always)]
pub(crate) fn exit_process(status: i32) -> ! {
    unsafe { libc::_exit(status) }
}

pub(crate) fn ignore_broken_pipes() {
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
    }
}

pub(crate) fn raise_signal(signal: i32) -> ! {
    unsafe {
        if signal == libc::SIGPIPE {
            libc::signal(libc::SIGPIPE, libc::SIG_DFL);
            let mut pipe = mem::zeroed();
            libc::sigemptyset(&mut pipe);
            libc::sigaddset(&mut pipe, libc::SIGPIPE);
            libc::sigprocmask(libc::SIG_UNBLOCK, &pipe, ptr::null_mut());
            libc::raise(libc::SIGPIPE);
        }
        libc::signal(libc::SIGABRT, libc::SIG_DFL);
        libc::abort();
    }
}

pub(crate) unsafe fn environment_entry(index: i64) -> *const c_char {
    unsafe extern "C" {
        static mut environ: *mut *mut c_char;
    }
    unsafe {
        let mut at = environ;
        if at.is_null() || index < 0 {
            return ptr::null();
        }
        for _ in 0..index {
            if (*at).is_null() {
                return ptr::null();
            }
            at = at.add(1);
        }
        *at
    }
}

pub(crate) unsafe fn environment(name: *const c_char) -> *const c_char {
    unsafe { libc::getenv(name) }
}

pub(crate) unsafe fn set_environment(
    name: *const c_char,
    value: *const c_char,
    overwrite: bool,
) -> Result<(), i32> {
    status(unsafe { libc::setenv(name, value, overwrite as i32) })
}

pub(crate) unsafe fn unset_environment(name: *const c_char) -> Result<(), i32> {
    status(unsafe { libc::unsetenv(name) })
}

pub(crate) fn error_text(code: i32) -> *const c_char {
    unsafe { libc::strerror(code) }
}

pub(crate) fn sleep(seconds: i64, nanoseconds: i64) -> Result<(), i32> {
    let duration = libc::timespec {
        tv_sec: seconds,
        tv_nsec: nanoseconds,
    };
    status(unsafe { libc::nanosleep(&duration, ptr::null_mut()) })
}

pub(crate) fn time() -> i64 {
    unsafe { libc::time(ptr::null_mut()) }
}
pub(crate) fn pid() -> i64 {
    unsafe { libc::getpid() as i64 }
}
pub(crate) fn processors() -> i64 {
    unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) }
}

pub(crate) fn clock(id: libc::clockid_t) -> Result<(i64, i64), i32> {
    unsafe {
        let mut reading: libc::timespec = mem::zeroed();
        status(libc::clock_gettime(id, &mut reading))?;
        Ok((reading.tv_sec, reading.tv_nsec))
    }
}

static mut INITIAL: Option<libc::termios> = None;

pub(crate) unsafe fn raw_mode() -> Result<(), i32> {
    unsafe {
        let mut mode: libc::termios = mem::zeroed();
        status(libc::tcgetattr(libc::STDIN_FILENO, &mut mode))?;
        let saved = INITIAL;
        if saved.is_none() {
            INITIAL = Some(mode);
        }
        mode.c_lflag &= !(libc::ECHO | libc::ICANON);
        status(libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &mode))
    }
}

pub(crate) unsafe fn restore_mode() {
    unsafe {
        if let Some(mode) = INITIAL {
            libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &mode);
        }
    }
}

pub(crate) fn terminal_size() -> (i64, i64) {
    unsafe {
        let mut size: libc::winsize = mem::zeroed();
        if libc::ioctl(libc::STDIN_FILENO, libc::TIOCGWINSZ, &mut size) != 0
            && libc::ioctl(libc::STDOUT_FILENO, libc::TIOCGWINSZ, &mut size) != 0
        {
            return (0, 0);
        }
        (size.ws_col as i64, size.ws_row as i64)
    }
}
