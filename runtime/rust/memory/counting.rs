// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! The owning thread changes counts. Static headers can live in read-only
//! memory, and saturated headers never become counted again.

use super::{Header, free_cell};
#[cfg(idris_rt_checked)]
use crate::end;
use core::ptr;

#[inline(always)]
unsafe fn count(cell: *mut Header) -> u32 {
    let n = unsafe { (*cell).count };
    // A claimed cell keeps its final count of one. Static and lexical
    // headers have count zero and need no storage before the header.
    #[cfg(idris_rt_checked)]
    if n == 1 {
        unsafe { super::native::cell_class(cell.cast()) };
    }
    n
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

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_token(cell: *mut Header) {
    unsafe {
        claimed(cell);
        free_cell(cell.cast());
    }
}

#[cfg_attr(idris_rt_checked, inline(never))]
#[cfg_attr(not(idris_rt_checked), expect(unused_attributes))]
#[cfg_attr(not(idris_rt_checked), inline)]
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

#[cfg_attr(idris_rt_checked, inline(never))]
#[cfg_attr(not(idris_rt_checked), expect(unused_attributes))]
#[cfg_attr(not(idris_rt_checked), inline)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_str(cell: *mut Header) {
    unsafe {
        let sz = (*cell).info as usize;
        if sz != 0 {
            idris_rt_free_sized(cell, sz as i64);
        } else {
            idris_rt_free_token(cell);
        }
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_maybe_token(cell: *mut Header) {
    if !cell.is_null() {
        unsafe { idris_rt_free_token(cell) };
    }
}

// Release a linear spine whose only managed field is its self-link at
// `next_off` (null-niched). Hoists the sole-shard bin head/count into
// registers across the entire chain.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_spine(mut cell: *mut u8, next_off: i64, size: i64) {
    let off = next_off as usize;
    #[cfg(all(not(idris_rt_checked), not(target_arch = "wasm64")))]
    if unsafe { super::native::cache::free_spine(cell, off, size as usize) } {
        return;
    }
    loop {
        let next = unsafe { cell.add(off).cast::<*mut u8>().read() };
        unsafe { idris_rt_free_sized(cell.cast(), size) };
        if next.is_null() || !unsafe { idris_rt_last_cell(next) } {
            break;
        }
        cell = next;
    }
}
