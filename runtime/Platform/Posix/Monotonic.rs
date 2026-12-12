// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use core::mem::MaybeUninit;

// Only elapsed intervals are observable. A missing clock disables sampling.
pub fn nanos() -> Option<u64> {
    let mut value = MaybeUninit::uninit();
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, value.as_mut_ptr()) } != 0 {
        return None;
    }
    let t = unsafe { value.assume_init() };
    Some(
        (t.tv_sec as u64)
            .wrapping_mul(1_000_000_000)
            .wrapping_add(t.tv_nsec as u64),
    )
}
