// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Allocate a single pthread key for entry from generated code, GMP and
//! hosted workers. Only the first attachment builds the process heap.

use core::{
    ffi::c_void,
    ptr,
    sync::atomic::{AtomicBool, Ordering},
};

static mut START: libc::pthread_mutex_t = libc::PTHREAD_MUTEX_INITIALIZER;
static mut KEY: libc::pthread_key_t = 0;
static PUBLISHED: AtomicBool = AtomicBool::new(false);

#[cfg(target_os = "linux")]
type Affinity = unsafe extern "C" fn(*mut c_void) -> i32;

// Only the owner thread launches tools. Between opening the domain and
// joining it, a child would otherwise inherit the primary's single CPU.
#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
pub(crate) struct Placement {
    domain: *mut c_void,
    enter: Affinity,
    leave: Affinity,
}

#[cfg(target_os = "linux")]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_domain_affinity(
    domain: *mut c_void,
    enter: Option<Affinity>,
    leave: Option<Affinity>,
) {
    let placement = match (enter, leave) {
        (Some(enter), Some(leave)) if !domain.is_null() => Some(Placement { domain, enter, leave }),
        (None, None) if domain.is_null() => None,
        _ => unsafe { libc::abort() },
    };
    unsafe { (*crate::memory::current()).placement = placement };
}

#[cfg(target_os = "linux")]
pub(super) unsafe fn with_child_cpus<T>(launch: impl FnOnce() -> Result<T, i32>) -> Result<T, i32> {
    let Some(placement) = (unsafe { (*crate::memory::current()).placement }) else {
        return launch();
    };
    let error = unsafe { (placement.enter)(placement.domain) };
    if error != 0 {
        return Err(error);
    }
    // Capture the operation's errno before the owner restores its mask.
    let result = launch();
    if unsafe { (placement.leave)(placement.domain) } != 0 {
        unsafe { libc::abort() }
    }
    result
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_thread_identity() -> usize {
    unsafe { libc::pthread_self() as usize }
}

pub(crate) fn initialise(
    destructor: unsafe extern "C" fn(*mut c_void),
    start: impl FnOnce() -> bool,
) -> Result<(), i32> {
    if PUBLISHED.load(Ordering::Acquire) {
        return Ok(());
    }
    unsafe {
        let lock = &raw mut START;
        if libc::pthread_mutex_lock(lock) != 0 {
            libc::abort();
        }
        let result = if PUBLISHED.load(Ordering::Relaxed) {
            Ok(())
        } else {
            let error = libc::pthread_key_create(&raw mut KEY, Some(destructor));
            if error != 0 {
                Err(error)
            } else if start() {
                PUBLISHED.store(true, Ordering::Release);
                Ok(())
            } else {
                libc::pthread_key_delete(KEY);
                Err(libc::ENOMEM)
            }
        };
        if libc::pthread_mutex_unlock(lock) != 0 {
            libc::abort();
        }
        result
    }
}

#[inline(always)]
pub(crate) fn registered() -> *mut c_void {
    if PUBLISHED.load(Ordering::Acquire) {
        unsafe { current() }
    } else {
        ptr::null_mut()
    }
}

// The caller has observed publication before entering managed execution.
#[inline(always)]
pub(crate) unsafe fn current() -> *mut c_void {
    unsafe { libc::pthread_getspecific(KEY) }
}

pub(crate) unsafe fn set(value: *mut c_void) -> Result<(), i32> {
    match unsafe { libc::pthread_setspecific(KEY, value) } {
        0 => Ok(()),
        error => Err(error),
    }
}
