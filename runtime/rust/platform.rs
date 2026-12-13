// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native host boundary. Capture errno at the call that set it. Heap
//! reservations are inaccessible until the runtime commits whole pages.

use core::mem;
#[cfg(target_vendor = "apple")]
use core::ptr;

mod cgroups;
pub(crate) mod children;
mod files;
pub(crate) mod local;
mod process;
mod stacks;
pub(crate) use cgroups::cgroup_limit;
pub(crate) use files::*;
pub(crate) use process::*;
pub(crate) use stacks::*;

pub(crate) const PAGE: usize = {
    let bytes = crate::setting(env!("IDRIS_RT_PAGE_SIZE"));
    assert!(bytes >= 4 && bytes.is_power_of_two());
    bytes
};

#[inline(always)]
fn errno_slot() -> *mut i32 {
    #[cfg(target_vendor = "apple")]
    unsafe {
        libc::__error()
    }
    #[cfg(target_os = "linux")]
    unsafe {
        libc::__errno_location()
    }
}

#[inline(always)]
fn errno() -> i32 {
    unsafe { *errno_slot() }
}

fn status(code: i32) -> Result<(), i32> {
    if code == 0 { Ok(()) } else { Err(errno()) }
}

#[inline(always)]
pub(crate) fn cpu_features() -> u64 {
    unsafe extern "C" {
        fn idris_rt_cpu_features() -> u64;
    }
    unsafe { idris_rt_cpu_features() }
}

#[inline(always)]
pub(crate) fn system_page_size() -> usize {
    unsafe { libc::sysconf(libc::_SC_PAGESIZE) as usize }
}

pub(crate) fn address_space_limit() -> usize {
    unsafe {
        let mut limit: libc::rlimit = mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_AS, &mut limit) != 0
            || limit.rlim_cur == libc::RLIM_INFINITY
        {
            usize::MAX
        } else {
            limit.rlim_cur as usize
        }
    }
}

pub(crate) fn commit_limit() -> usize {
    #[cfg(target_vendor = "apple")]
    {
        usize::MAX
    }
    #[cfg(target_os = "linux")]
    unsafe {
        cgroup_limit(c"".as_ptr())
    }
}

const ANON: i32 = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS;

#[cfg(target_vendor = "apple")]
fn reserve(size: usize) -> *mut u8 {
    let p = unsafe { libc::mmap(ptr::null_mut(), size, libc::PROT_NONE, ANON, -1, 0) };
    if p == libc::MAP_FAILED {
        ptr::null_mut()
    } else {
        p.cast()
    }
}

pub(crate) unsafe fn commit(p: *mut u8, size: usize) -> bool {
    unsafe { libc::mprotect(p.cast(), size, libc::PROT_READ | libc::PROT_WRITE) == 0 }
}

pub(crate) unsafe fn release(p: *mut u8, size: usize) {
    unsafe {
        libc::munmap(p.cast(), size);
    }
}

pub(crate) enum Placed {
    Reserved,
    Occupied,
    Refused,
}

pub(crate) fn reserve_at(base: usize, size: usize) -> Placed {
    #[cfg(target_vendor = "apple")]
    let flags = ANON;
    #[cfg(target_os = "linux")]
    let flags = ANON | libc::MAP_FIXED_NOREPLACE;
    let p = unsafe { libc::mmap(base as *mut _, size, libc::PROT_NONE, flags, -1, 0) };
    if p == libc::MAP_FAILED {
        #[cfg(target_os = "linux")]
        if errno() == libc::EEXIST {
            return Placed::Occupied;
        }
        return Placed::Refused;
    }
    if p as usize == base {
        return Placed::Reserved;
    }
    // Darwin and older Linux kernels treat the requested address as a hint.
    unsafe {
        release(p.cast(), size);
    }
    Placed::Occupied
}

// A device app may have a much smaller virtual address space than a
// desktop process. Probe for a real gap without committing its pages.
#[cfg(target_os = "ios")]
pub(crate) fn heap_span(alignment: usize) -> (usize, usize) {
    let limit = address_space_limit().min(isize::MAX as usize);
    let mut bytes = limit - limit % PAGE;
    while bytes > alignment {
        let p = reserve(bytes);
        if !p.is_null() {
            unsafe { release(p, bytes) };
            let base = p.addr().next_multiple_of(alignment);
            return (base, bytes - (base - p.addr()));
        }
        bytes = (bytes / 2) & !(PAGE - 1);
    }
    (0, 0)
}

#[cfg(not(target_os = "ios"))]
pub(crate) fn heap_span(alignment: usize) -> (usize, usize) {
    #[cfg(target_os = "macos")]
    let (start, top) = {
        // Darwin allocates upwards. A free span twice as large as the
        // alignment must contain one aligned region. MACH_VM_MAX_ADDRESS
        // ends the arm64 user address space 32 MiB below 128 TiB.
        let p = reserve(2 * alignment);
        if p.is_null() {
            return (0, 0);
        }
        unsafe {
            release(p, 2 * alignment);
        }
        (p as usize, 0x0000_7fff_fe00_0000usize)
    };
    #[cfg(target_os = "linux")]
    let (start, top) = {
        // Linux places the initial stack near the top and maps downwards.
        let local = 0u8;
        let stack = &raw const local as usize;
        (
            unsafe { libc::sbrk(0) as usize },
            1usize.wrapping_shl(usize::BITS - stack.leading_zeros()),
        )
    };
    let base = (start + alignment - 1) & !(alignment - 1);
    (base, top.saturating_sub(base))
}
