// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![no_std]

use core::ffi::c_void;
use reactor::{Operation, sleep_ns};

unsafe extern "C" {
    fn idris_rt_shard_wake(rt: *mut c_void, token: u64, arm: u64) -> bool;
    fn idris_rt_panic() -> !;
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { idris_rt_panic() }
}

static TIMER: Operation<bool> = Operation::new();

// The descriptor remains outstanding until this owner consumes the ticket.
// Waking it cannot run another poll or release the enclosing domain.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn begin_timer(rt: *mut c_void, token: u64, arm: u64, ns: u64) -> u64 {
    let future = async move {
        let elapsed = sleep_ns(ns).await;
        let woke = unsafe { idris_rt_shard_wake(rt, token, arm) };
        elapsed.is_ok() && woke
    };
    unsafe { TIMER.start(future) }.map_or(0, |ticket| ticket.into_raw())
}

// A late cancellation must observe the already committed result.
#[unsafe(no_mangle)]
pub extern "C" fn timer_committed(key: u64) -> bool {
    TIMER.ticket(key).cancel() == Ok(Some(true))
}

// The Linux core library's unwind tables name a personality. No panic of
// this program unwinds, so none is ever called.
#[cfg(target_os = "linux")]
#[unsafe(no_mangle)]
extern "C" fn rust_eh_personality() {}
