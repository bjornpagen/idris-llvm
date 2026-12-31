// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Allocate a single pthread key for entry from generated code, GMP and
//! hosted workers. Only the first attachment builds the process heap.

use crate::memory::Local;
use core::{ffi::c_void, ptr, sync::atomic::{AtomicBool, AtomicPtr, Ordering}};

static mut START: libc::pthread_mutex_t = libc::PTHREAD_MUTEX_INITIALIZER;
static mut KEY: libc::pthread_key_t = 0;
static PUBLISHED: AtomicBool = AtomicBool::new(false);

// Both addresses stay read-only. Empty bins and stacks with no room force an owner lookup.
static mut CLOSED: [Local; 2] = [Local::CLOSED, Local::CLOSED];
const UNBOUND: *mut Local = (&raw mut CLOSED).cast();
const MULTI: *mut Local = UNBOUND.wrapping_add(1);
static SOLE: AtomicPtr<Local> = AtomicPtr::new(UNBOUND);

#[inline(always)]
pub(crate) fn cache() -> *mut Local { SOLE.load(Ordering::Relaxed) }

#[cfg(target_os = "linux")]
type Affinity = unsafe extern "C" fn(*mut c_void) -> i32;

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
pub(crate) struct Placement { domain: *mut c_void, enter: Affinity, leave: Affinity }

#[cfg(target_os = "linux")]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_domain_affinity(
    domain: *mut c_void, enter: Option<Affinity>, leave: Option<Affinity>,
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
    let Some(p) = (unsafe { (*crate::memory::current()).placement }) else { return launch(); };
    let error = unsafe { (p.enter)(p.domain) };
    if error != 0 { return Err(error); }
    let result = launch();
    if unsafe { (p.leave)(p.domain) } != 0 { unsafe { libc::abort() } }
    result
}

#[cfg(not(target_os = "linux"))]
pub(crate) unsafe fn with_child_cpus<T>(launch: impl FnOnce() -> Result<T, i32>) -> Result<T, i32> { launch() }

#[unsafe(no_mangle)]
extern "C" fn idris_rt_thread_identity() -> usize { unsafe { libc::pthread_self() as usize } }

pub(crate) fn initialise(
    destructor: unsafe extern "C" fn(*mut c_void), start: impl FnOnce() -> bool,
) -> Result<(), i32> {
    if PUBLISHED.load(Ordering::Acquire) { return Ok(()); }
    unsafe {
        let lock = &raw mut START;
        if libc::pthread_mutex_lock(lock) != 0 { libc::abort(); }
        let result = if PUBLISHED.load(Ordering::Relaxed) {
            Ok(())
        } else {
            let error = libc::pthread_key_create(&raw mut KEY, Some(destructor));
            if error != 0 { Err(error) }
            else if start() { PUBLISHED.store(true, Ordering::Release); Ok(()) }
            else { libc::pthread_key_delete(KEY); Err(libc::ENOMEM) }
        };
        if libc::pthread_mutex_unlock(lock) != 0 { libc::abort(); }
        result
    }
}

#[inline(always)]
pub(crate) fn registered() -> *mut c_void {
    if PUBLISHED.load(Ordering::Acquire) { unsafe { libc::pthread_getspecific(KEY) } } else { ptr::null_mut() }
}

// Before attaching the caller may not inspect another thread's Local.
pub(crate) fn has_owner() -> bool { let p = cache(); p != UNBOUND && p != MULTI }

#[inline(always)]
pub(crate) unsafe fn sole() -> Option<*mut Local> {
    let p = cache();
    (!unsafe { (*p).allocator.is_null() }).then_some(p)
}

// An attached thread that saw no sole owner remains in shared mode.
#[cold]
#[inline(never)]
pub(crate) unsafe fn current_slow() -> *mut Local { unsafe { libc::pthread_getspecific(KEY).cast() } }

#[inline(always)]
pub(crate) unsafe fn current() -> *mut Local { unsafe { sole().unwrap_or_else(|| current_slow()) } }

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_enter_multi() { SOLE.store(MULTI, Ordering::Release); }

fn set_key(value: *mut c_void) -> Result<(), i32> {
    match unsafe { libc::pthread_setspecific(KEY, value) } { 0 => Ok(()), error => Err(error) }
}

pub(crate) unsafe fn bind(value: *mut c_void) -> Result<(), i32> {
    set_key(value)?;
    if SOLE.compare_exchange(UNBOUND, value.cast(), Ordering::Release, Ordering::Relaxed).is_err() { idris_rt_enter_multi(); }
    Ok(())
}

pub(crate) unsafe fn restore(value: *mut c_void) -> Result<(), i32> { idris_rt_enter_multi(); set_key(value) }

pub(crate) unsafe fn unbind() -> Result<(), i32> { unsafe { restore(ptr::null_mut()) } }
