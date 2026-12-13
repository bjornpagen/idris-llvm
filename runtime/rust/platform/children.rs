// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! The isolated tool supervisor is the sole parent and reaper of its
//! compiler processes. A single blocking wait covers all active chains.

#[cfg(target_vendor = "apple")]
fn errno() -> i32 {
    unsafe { *libc::__error() }
}
#[cfg(target_os = "linux")]
fn errno() -> i32 {
    unsafe { *libc::__errno_location() }
}

/// # Safety
/// The calling process must own all of its children exclusively. Do not
/// use in a hosted VM where another subsystem may also be waiting.
pub unsafe fn wait_any() -> Result<(u32, i32), i32> {
    loop {
        let mut status = 0;
        let pid = unsafe { libc::waitpid(-1, &mut status, 0) };
        if pid < 0 {
            let e = errno();
            if e != libc::EINTR {
                return Err(e);
            }
        } else if libc::WIFEXITED(status) || libc::WIFSIGNALED(status) {
            return Ok((pid as u32, status));
        }
    }
}
