// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! The owner leaves static and saturated counts untouched. Their next counts
//! are the lowest two values on retain and the highest two on release.

use super::{Header, free_cell};
#[cfg(idris_rt_checked)]
use crate::end;

#[inline(always)]
unsafe fn count(cell: *mut Header) -> u32 {
    let n = unsafe { (*cell).count };
    #[cfg(idris_rt_checked)]
    if n == 1 { unsafe { super::native::cell_class(cell.cast()) }; }
    n
}

#[inline(always)]
unsafe fn claimed(_cell: *mut Header) {
    #[cfg(idris_rt_checked)]
    if unsafe { count(_cell) } != 1 { end::claimed_cell_referenced(); }
}

#[unsafe(export_name = "idris_rt_inc_cell")]
pub(crate) unsafe extern "C" fn inc_cell(cell: *mut Header) {
    let next = unsafe { count(cell) }.wrapping_add(1);
    if next > 1 { unsafe { (*cell).count = next }; }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_last_cell(cell: *mut Header) -> bool {
    let next = unsafe { count(cell) }.wrapping_sub(1);
    if next >= u32::MAX - 1 { return false; }
    if next != 0 { unsafe { (*cell).count = next }; }
    next == 0
}

#[inline]
#[cfg(not(target_arch = "wasm64"))]
pub(crate) unsafe fn drop_leaf(cell: *mut u8) { if unsafe { idris_rt_last_cell(cell.cast()) } { unsafe { free_cell(cell) }; } }

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn idris_rt_last_maybe_cell(word: *mut u8) -> bool { !word.is_null() && unsafe { idris_rt_last_cell(word.cast()) } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_is_unique(cell: *mut Header) -> bool { unsafe { count(cell) == 1 } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_unshare(cell: *mut Header) { unsafe { idris_rt_last_cell(cell) }; }

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_token(cell: *mut Header) { unsafe { claimed(cell); free_cell(cell.cast()); } }

#[cfg_attr(idris_rt_checked, inline(never))]
#[cfg_attr(not(idris_rt_checked), expect(unused_attributes))]
#[cfg_attr(not(idris_rt_checked), inline)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_sized(cell: *mut Header, _size: i64) {
    unsafe {
        claimed(cell);
        #[cfg(not(target_arch = "wasm64"))] super::native::free_sized(cell.cast(), _size as usize);
        #[cfg(target_arch = "wasm64")] free_cell(cell.cast());
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_str(cell: *mut Header) {
    let sz = unsafe { (*cell).info as usize };
    unsafe { if sz != 0 { idris_rt_free_sized(cell, sz as i64); } else { idris_rt_free_token(cell); } }
}

#[inline(never)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_maybe_token(cell: *mut Header) { if !cell.is_null() { unsafe { idris_rt_free_token(cell) }; } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_free_spine(mut cell: *mut u8, next_off: i64, size: i64) {
    let off = next_off as usize;
    #[cfg(all(not(idris_rt_checked), not(target_arch = "wasm64")))]
    if unsafe { super::native::cache::free_spine(cell, off, size as usize) } { return; }
    loop {
        let next = unsafe { cell.add(off).cast::<*mut u8>().read() };
        unsafe { idris_rt_free_sized(cell.cast(), size) };
        if !unsafe { idris_rt_last_maybe_cell(next) } { break; }
        cell = next;
    }
}
