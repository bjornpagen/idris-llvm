// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! One 64-bit runtime. The host supplies allocation, termination and I/O.

#![no_std]
#![cfg_attr(target_arch = "wasm64", feature(simd_wasm64))]
#![deny(unsafe_op_in_unsafe_fn)]

#[cfg(not(target_pointer_width = "64"))]
compile_error!("The runtime requires a 64-bit address space");

extern crate alloc;
#[cfg(not(target_arch = "wasm64"))]
mod jobs;
#[cfg(target_arch = "wasm64")]
mod wasm;

mod frames;
mod kt128;
mod strings;
mod word;

#[cfg(not(target_arch = "wasm64"))]
mod end;
#[cfg(not(target_arch = "wasm64"))]
mod io;
mod memory;
#[cfg(not(target_arch = "wasm64"))]
mod numeric;
#[cfg(not(target_arch = "wasm64"))]
mod platform;
#[cfg(not(target_arch = "wasm64"))]
mod start;

#[cfg(not(target_arch = "wasm64"))]
pub(crate) const fn setting(text: &str) -> usize {
    match usize::from_str_radix(text, 10) {
        Ok(n) => n,
        Err(_) => panic!("expected a machine-sized runtime setting"),
    }
}

#[cfg(not(target_arch = "wasm64"))]
const OUTSIDE: usize = setting(env!("IDRIS_RT_OUTSIDE_STACK_BYTES"));

#[cfg(not(target_arch = "wasm64"))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    idris_rt_panic()
}

// A composed Rust import reaches the same failure path as this crate.
#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
#[inline(never)]
#[cold]
extern "C" fn idris_rt_panic() -> ! {
    unsafe { end::library_failed(c"runtime invariant violated".as_ptr()) }
}
