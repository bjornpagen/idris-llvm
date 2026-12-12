// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! The owning thread changes counts. Static headers can live in read-only
//! memory, and saturated headers never become counted again.

#[cfg(not(target_arch = "wasm64"))]
use super::TAG_MASK;
use super::{Header, free_cell};
#[cfg(idris_rt_checked)]
use crate::end;
use core::ptr;

#[inline(always)]
unsafe fn count(cell: *mut Header) -> u32 {
    #[cfg(idris_rt_checked)]
    if unsafe { (*cell).info } == super::FREED {
        end::count_of_dead_cell();
    }
    unsafe { (*cell).count }
}

#[inline(always)]
unsafe fn claimed(_cell: *mut Header) {
    #[cfg(idris_rt_checked)]
    if unsafe { count(_cell) } != 1 {
        end::claimed_cell_referenced();
    }
}

#[inline(always)]
fn counted(n: u32) -> bool {
    n.wrapping_sub(1) < u32::MAX - 1
}

#[unsafe(export_name = "idris_rt_inc_cell")]
pub(crate) unsafe extern "C" fn inc_cell(cell: *mut u8) {
    let cell = cell.cast::<Header>();
    let n = unsafe { count(cell) };
    if counted(n) {
        unsafe { (*cell).count = n + 1 };
    }
}

// Leave the count at one on the last reference. Its typed release owns
// every field and will free the cell after releasing them.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_last_cell(cell: *mut u8) -> bool {
    let cell = cell.cast::<Header>();
    let n = unsafe { count(cell) };
    // Only 2 .. MAX-1 change. The marks and the last reference stay put.
    if n.wrapping_sub(2) < u32::MAX - 2 {
        unsafe { (*cell).count = n - 1 };
    }
    n == 1
}

#[inline]
#[cfg(not(target_arch = "wasm64"))]
pub(crate) unsafe fn drop_leaf(cell: *mut u8) {
    if unsafe { idris_rt_last_cell(cell) } {
        unsafe { free_cell(cell) };
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_inc_maybe_cell(word: *mut u8) {
    if !word.is_null() {
        unsafe { inc_cell(word) };
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_last_maybe_cell(word: *mut u8) -> bool {
    !word.is_null() && unsafe { idris_rt_last_cell(word) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_inc_big(word: i64) {
    if word & 1 == 0 {
        unsafe { inc_cell(ptr::with_exposed_provenance_mut(word as usize)) };
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_last_big(word: i64) -> bool {
    word & 1 == 0 && unsafe { idris_rt_last_cell(ptr::with_exposed_provenance_mut(word as usize)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_is_unique(cell: *mut Header) -> bool {
    unsafe { count(cell) == 1 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_unshare(cell: *mut Header) {
    let n = unsafe { count(cell) };
    if counted(n) {
        unsafe { (*cell).count = n - 1 };
    }
}

// A dying list stores a 48-bit heap address in the count and the upper
// half of info. The low half stays available for constructor dispatch.
#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_dying_push(cell: *mut Header, top: *mut Header) -> *mut Header {
    let next = top.expose_provenance();
    unsafe {
        claimed(cell);
        (*cell).count = next as u32;
        (*cell).info = ((*cell).info & TAG_MASK) | ((next >> 32) as u32) << 16;
    }
    cell
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_dying_next(cell: *mut Header) -> *mut Header {
    unsafe {
        let info = (*cell).info;
        let next = (*cell).count as usize | (((info >> 16) as usize) << 32);
        #[cfg(idris_rt_checked)]
        {
            // The checked free reads both fields even when LLVM can see
            // this address dies at the next call.
            (&raw mut (*cell).count).write_volatile(1);
            (&raw mut (*cell).info).write_volatile(info & TAG_MASK);
        }
        #[cfg(not(idris_rt_checked))]
        {
            (*cell).info = info & TAG_MASK;
        }
        ptr::with_exposed_provenance_mut(next)
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_token(cell: *mut Header) {
    unsafe {
        claimed(cell);
        free_cell(cell.cast());
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_sized(cell: *mut Header, _size: i64) {
    unsafe {
        claimed(cell);
        #[cfg(not(target_arch = "wasm64"))]
        super::native::free_sized(cell.cast(), _size as usize);
        #[cfg(target_arch = "wasm64")]
        free_cell(cell.cast());
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_maybe_token(cell: *mut Header) {
    if !cell.is_null() {
        unsafe { idris_rt_free_token(cell) };
    }
}
