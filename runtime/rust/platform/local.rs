// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Allocate a single pthread key for entry from generated code, GMP and
//! hosted workers. Only the first attachment builds the process heap.

use core::{
    ffi::c_void,
    ptr,
    sync::atomic::{AtomicBool, AtomicPtr, Ordering},
};

static mut START: libc::pthread_mutex_t = libc::PTHREAD_MUTEX_INITIALIZER;
static mut KEY: libc::pthread_key_t = 0;
static PUBLISHED: AtomicBool = AtomicBool::new(false);

// Monotonic shard ownership state encoded in one word (zero TLS sections):
//   0 (null)  : no shard has attached yet
//   ptr (> 1) : the first and sole shard ever attached in this process
//   1 (MULTI) : more than one shard attached, or the sole shard detached
const MULTI: *mut c_void = ptr::without_provenance_mut(1);
static SOLE: AtomicPtr<c_void> = AtomicPtr::new(ptr::null_mut());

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
pub(crate) unsafe fn with_child_cpus<T>(launch: impl FnOnce() -> Result<T, i32>) -> Result<T, i32> {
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
        unsafe { libc::pthread_getspecific(KEY) }
    } else {
        ptr::null_mut()
    }
}

// When non-None, this thread is the only shard that has ever attached in this
// process, proving both `current() == p` and single-origin heap ownership.
#[inline(always)]
pub(crate) fn sole() -> Option<*mut c_void> {
    let p = SOLE.load(Ordering::Relaxed);
    if p.addr() > 1 { Some(p) } else { None }
}

#[cold]
#[inline(never)]
unsafe fn current_slow() -> *mut c_void {
    unsafe { libc::pthread_getspecific(KEY) }
}

// The caller has observed publication before entering managed execution.
#[inline(always)]
pub(crate) unsafe fn current() -> *mut c_void {
    if let Some(p) = sole() {
        return p;
    }
    unsafe { current_slow() }
}

// Called strictly before spawning any additional shard thread so the
// pthread_create happens-before edge guarantees every thread sees MULTI.
#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_enter_multi() {
    SOLE.store(MULTI, Ordering::Release);
}

pub(crate) unsafe fn bind(value: *mut c_void) -> Result<(), i32> {
    match unsafe { libc::pthread_setspecific(KEY, value) } {
        0 => {
            if SOLE
                .compare_exchange(ptr::null_mut(), value, Ordering::Release, Ordering::Relaxed)
                .is_err()
            {
                SOLE.store(MULTI, Ordering::Release);
            }
            Ok(())
        }
        error => Err(error),
    }
}

pub(crate) unsafe fn restore(value: *mut c_void) -> Result<(), i32> {
    SOLE.store(MULTI, Ordering::Release);
    match unsafe { libc::pthread_setspecific(KEY, value) } {
        0 => Ok(()),
        error => Err(error),
    }
}

pub(crate) unsafe fn unbind() -> Result<(), i32> {
    SOLE.store(MULTI, Ordering::Release);
    match unsafe { libc::pthread_setspecific(KEY, ptr::null_mut()) } {
        0 => Ok(()),
        error => Err(error),
    }
}
