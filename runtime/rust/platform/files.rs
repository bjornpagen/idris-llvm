// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{errno, errno_slot, status};
use core::{ffi::c_char, mem, ptr};

#[derive(Clone, Copy)]
pub(crate) enum Access {
    Read,
    Truncate,
    Append,
    Update,
    Replace,
    Extend,
}

impl Access {
    pub(crate) fn reads(self) -> bool {
        !matches!(self, Self::Truncate | Self::Append)
    }
    pub(crate) fn writes(self) -> bool {
        !matches!(self, Self::Read)
    }

    pub(crate) unsafe fn open(self, path: *const c_char) -> Result<OpenFile, i32> {
        let flags = match self {
            Self::Read => libc::O_RDONLY,
            Self::Truncate => libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
            Self::Append => libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND,
            Self::Update => libc::O_RDWR,
            Self::Replace => libc::O_RDWR | libc::O_CREAT | libc::O_TRUNC,
            Self::Extend => libc::O_RDWR | libc::O_CREAT | libc::O_APPEND,
        };
        let fd = unsafe { libc::open(path, flags | libc::O_CLOEXEC, 0o666i32) };
        if fd < 0 {
            return Err(errno());
        }
        Ok(OpenFile {
            fd,
            access: self,
            pipe: None,
        })
    }
}

// A child owns the descriptor until pclose reaps it. The channel does all
// buffering through the descriptor and never mixes in stdio reads or writes.
pub(crate) struct OpenFile {
    pub(crate) fd: i32,
    pub(crate) access: Access,
    pipe: Option<ptr::NonNull<libc::FILE>>,
}

impl OpenFile {
    pub(crate) const STDIN: Self = Self {
        fd: libc::STDIN_FILENO,
        access: Access::Read,
        pipe: None,
    };

    pub(crate) unsafe fn pipe(command: *const c_char, mode: &[u8]) -> Result<Self, i32> {
        let (access, mode) = match mode {
            b"r" => (Access::Read, c"r"),
            b"w" => (Access::Truncate, c"w"),
            _ => return Err(libc::EINVAL),
        };
        let launch = || ptr::NonNull::new(unsafe { libc::popen(command, mode.as_ptr()) }).ok_or_else(errno);
        #[cfg(target_os = "linux")]
        let pipe = unsafe { super::local::with_child_cpus(launch) }?;
        #[cfg(not(target_os = "linux"))]
        let pipe = launch()?;
        let fd = unsafe { libc::fileno(pipe.as_ptr()) };
        if fd < 0 {
            let error = errno();
            unsafe { libc::pclose(pipe.as_ptr()) };
            return Err(error);
        }
        Ok(Self {
            fd,
            access,
            pipe: Some(pipe),
        })
    }

    pub(crate) fn is_pipe(&self) -> bool {
        self.pipe.is_some()
    }

    pub(crate) fn close(self) -> Result<i32, i32> {
        let Some(pipe) = self.pipe else {
            return status(unsafe { libc::close(self.fd) }).map(|()| 0);
        };
        let code = unsafe { libc::pclose(pipe.as_ptr()) };
        if code < 0 {
            Err(errno())
        } else if libc::WIFEXITED(code) {
            Ok(libc::WEXITSTATUS(code))
        } else {
            // A signal has no exit code. The child was reaped successfully.
            Ok(-1)
        }
    }
}

pub(crate) fn seek_back(fd: i32, n: usize) -> bool {
    unsafe { libc::lseek(fd, -(n as i64), libc::SEEK_CUR) != -1 }
}

pub(crate) unsafe fn remove(path: *const c_char) -> Result<(), i32> {
    status(unsafe { libc::remove(path) })
}

pub(crate) unsafe fn chmod(path: *const c_char, mode: i64) -> Result<(), i32> {
    status(unsafe { libc::chmod(path, mode as libc::mode_t) })
}

pub(crate) fn stat(fd: i32) -> Result<libc::stat, i32> {
    unsafe {
        let mut file: libc::stat = mem::zeroed();
        status(libc::fstat(fd, &mut file))?;
        Ok(file)
    }
}

pub(crate) fn poll(fd: i32) -> Result<i64, i32> {
    if fd as usize >= libc::FD_SETSIZE {
        return Err(libc::EINVAL);
    }
    unsafe {
        let mut set: libc::fd_set = mem::zeroed();
        libc::FD_SET(fd, &mut set);
        let mut wait = libc::timeval {
            tv_sec: 1,
            tv_usec: 0,
        };
        let n = libc::select(
            fd + 1,
            &mut set,
            ptr::null_mut(),
            ptr::null_mut(),
            &mut wait,
        );
        if n < 0 { Err(errno()) } else { Ok(n as i64) }
    }
}

pub(crate) fn is_terminal(fd: i32) -> bool {
    unsafe { libc::isatty(fd) == 1 }
}

// Writes belong to the baseline as early startup errors use them too.
#[inline(always)]
pub(crate) unsafe fn write_all(fd: i32, mut p: *const u8, mut n: usize) -> Result<(), i32> {
    while n > 0 {
        let step = unsafe { libc::write(fd, p.cast(), n) };
        if step < 0 {
            let e = errno();
            if e == libc::EINTR {
                continue;
            }
            return Err(e);
        }
        p = unsafe { p.add(step as usize) };
        n -= step as usize;
    }
    Ok(())
}

pub(crate) unsafe fn read_some(fd: i32, p: *mut u8, n: usize) -> Result<usize, i32> {
    loop {
        let got = unsafe { libc::read(fd, p.cast(), n) };
        if got >= 0 {
            return Ok(got as usize);
        }
        let e = errno();
        if e != libc::EINTR {
            return Err(e);
        }
    }
}

pub(crate) unsafe fn current_directory(out: *mut c_char, n: usize) -> Result<(), i32> {
    if unsafe { libc::getcwd(out, n) }.is_null() {
        Err(errno())
    } else {
        Ok(())
    }
}

pub(crate) unsafe fn change_directory(path: *const c_char) -> Result<(), i32> {
    status(unsafe { libc::chdir(path) })
}

pub(crate) unsafe fn create_directory(path: *const c_char) -> Result<(), i32> {
    status(unsafe { libc::mkdir(path, 0o777) })
}

pub(crate) unsafe fn remove_directory(path: *const c_char) -> Result<(), i32> {
    status(unsafe { libc::rmdir(path) })
}

pub(crate) unsafe fn open_directory(path: *const c_char) -> Result<*mut libc::DIR, i32> {
    let d = unsafe { libc::opendir(path) };
    if d.is_null() { Err(errno()) } else { Ok(d) }
}

pub(crate) unsafe fn close_directory(dir: *mut libc::DIR) -> Result<(), i32> {
    status(unsafe { libc::closedir(dir) })
}

// Only readdir distinguishes EOF and failure by errno, so always reset it.
pub(crate) unsafe fn next_entry(dir: *mut libc::DIR) -> Result<*const c_char, i32> {
    unsafe {
        *errno_slot() = 0;
        let item = libc::readdir(dir);
        if item.is_null() {
            Err(errno())
        } else {
            Ok((&raw const (*item).d_name).cast())
        }
    }
}
