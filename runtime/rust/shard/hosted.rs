// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! The host VM owns thread creation and joining. A foreign wait borrows
//! only domain-owned storage, never a movable Scheme object.

use super::{Hooks, Launch, Life, Request, Runtime, Shard, admission, idris_rt_shard_ready};
use core::ptr::null_mut;

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_shard_host_abi() -> u64 {
    (1u64 << 32) | size_of::<super::Descriptor>() as u64
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_shard_host_open(workers: u32) -> *mut Runtime {
    // No VM thread can attach until the host receives the admitted domain.
    let request = Request { workers, ..Request::default() };
    let Ok((rt, _)) = admission::start(request, Hooks::default(), Launch::Hosted) else { return null_mut() };
    // If the owner cannot attach, retire the unpublished domain and its lease.
    if unsafe { super::ordered::idris_rt_reactor_attach() } != 0 {
        unsafe {
            super::require(idris_rt_shard_host_stop(rt));
            super::idris_rt_shard_shutdown(rt, None, null_mut());
        }
        return null_mut();
    }
    if workers > 1 {
        unsafe extern "C" {
            fn idris_rt_enter_multi();
        }
        unsafe { idris_rt_enter_multi() };
    }
    rt
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_width(rt: *const Runtime) -> u32 {
    unsafe { rt.as_ref() }.map_or(0, |rt| rt.count)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_host_attach(raw: *mut Runtime, id: u32) -> *mut Shard {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return null_mut() };
    if !matches!(rt.launch, Launch::Hosted) || id == 0 || id >= rt.count {
        return null_mut();
    }
    let state = rt.pool.0.lock();
    let slot = rt.slot(id);
    if state.life != Life::Initializing || unsafe { *slot.attached.get() } {
        return null_mut();
    }
    unsafe {
        *slot.attached.get() = true;
        *slot.thread.get() = libc::pthread_self();
    }
    drop(state);
    #[cfg(target_os = "linux")]
    let ok = rt.lease.as_ref().is_none_or(|lease| lease.attach(slot.cpu));
    #[cfg(target_vendor = "apple")]
    let ok = true;
    let handle = slot.handle.get();
    let attached = ok && unsafe { super::ordered::idris_rt_reactor_attach() } == 0;
    if unsafe { idris_rt_shard_ready(handle, attached) } {
        handle
    } else {
        if attached {
            unsafe { super::ordered::idris_rt_shard_detach() };
        }
        null_mut()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_host_commit(raw: *mut Runtime) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    if !matches!(rt.launch, Launch::Hosted) || !rt.slot(0).here() { return false; }
    let state = rt.pool.0.lock();
    // The sole participant starts running at open, but stop still revokes it.
    if rt.count == 1 { state.life == Life::Running } else { rt.commit(state) }
}

// Stop first, then wait for every Scheme thread to acknowledge exit under
// the host root lock. Only after that barrier may shutdown reclaim storage.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_host_stop(raw: *mut Runtime) -> bool {
    let Some(rt) = (unsafe { raw.as_ref() }) else { return false };
    if !matches!(rt.launch, Launch::Hosted) || !rt.slot(0).here() {
        return false;
    }
    let mut state = rt.pool.0.lock();
    if !state.scope.closed() || state.life == Life::ShuttingDown {
        return false;
    }
    state.life = Life::ShuttingDown;
    rt.shutting_down.store(true, super::SeqCst);
    rt.pool.0.changed.all();
    rt.notify_workers();
    drop(state);
    rt.wake_all();
    true
}
