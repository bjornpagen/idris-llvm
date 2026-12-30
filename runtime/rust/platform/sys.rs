// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

#[inline(always)]
pub(crate) fn errno_slot() -> *mut i32 {
    #[cfg(target_vendor = "apple")]
    unsafe { libc::__error() }
    #[cfg(target_os = "linux")]
    unsafe { libc::__errno_location() }
}

#[inline(always)]
pub(crate) fn errno() -> i32 { unsafe { *errno_slot() } }

#[allow(dead_code)]
pub(crate) fn retry(mut op: impl FnMut() -> isize) -> Result<isize, i32> {
    loop {
        let value = op();
        if value >= 0 { return Ok(value); }
        let error = errno();
        if error != libc::EINTR { return Err(error); }
    }
}

#[allow(dead_code)]
pub(crate) unsafe fn read_some(fd: i32, p: *mut u8, n: usize) -> Result<usize, i32> {
    retry(|| unsafe { libc::read(fd, p.cast(), n) }).map(|n| n as usize)
}

#[allow(dead_code)]
pub(crate) fn clock(id: libc::clockid_t) -> Result<(i64, i64), i32> {
    let mut t: libc::timespec = unsafe { core::mem::zeroed() };
    if unsafe { libc::clock_gettime(id, &mut t) } != 0 { return Err(errno()); }
    Ok((t.tv_sec, t.tv_nsec))
}

#[allow(dead_code)]
pub(crate) fn monotonic_ns() -> Result<u64, i32> {
    let (s, ns) = clock(libc::CLOCK_MONOTONIC)?;
    Ok((s as u64).saturating_mul(1_000_000_000).saturating_add(ns as u64))
}
