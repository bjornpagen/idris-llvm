// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A native program owns a single snmalloc heap and cache.

use super::heap;
#[cfg(idris_rt_checked)]
use super::{FREED, Header};
use crate::end;
use core::ptr;

#[inline]
pub(crate) fn class_size(size: usize) -> usize {
    unsafe { heap::idris_sn_round(size) }
}

// Keep the allocator call and retry off a cache hit's stack.
#[inline(never)]
#[unsafe(export_name = "idris_rt_allocate")]
pub(crate) unsafe extern "C" fn allocate(size: usize) -> *mut u8 {
    let block = unsafe { heap::idris_sn_try_alloc(size) };
    if block.is_null() {
        return unsafe { exhausted(size) };
    }
    block
}

#[unsafe(export_name = "idris_rt_release")]
pub(crate) unsafe extern "C" fn release(block: *mut u8) {
    unsafe { heap::idris_sn_dealloc(block) }
}

pub(crate) unsafe fn reallocate(block: *mut u8, size: usize) -> *mut u8 {
    unsafe {
        let held = heap::idris_sn_size(block);
        if class_size(size) == held {
            return block;
        }
        let moved = allocate(size);
        ptr::copy_nonoverlapping(block, moved, held.min(size));
        release(block);
        moved
    }
}

// Each bin groups requests that round up to the same multiple of a word.
// snmalloc verifies that this preserves the physical size class. The bins
// retain at most 4.375 MiB, drained before an out-of-memory decision.
#[cfg(not(idris_rt_checked))]
mod cache {
    use super::release;
    use core::ptr;

    const CAPACITY: u32 = 4096;
    const BINS: usize = 16;

    #[derive(Clone, Copy)]
    struct Bin {
        head: *mut u8,
        count: u32,
    }

    static mut CACHE: [Bin; BINS] = [Bin {
        head: ptr::null_mut(),
        count: 0,
    }; BINS];

    #[inline(always)]
    unsafe fn bin(size: usize) -> Option<*mut Bin> {
        let index = size.wrapping_sub(1) / size_of::<usize>();
        if index < BINS {
            Some(unsafe { (&raw mut CACHE).cast::<Bin>().add(index) })
        } else {
            None
        }
    }

    #[inline(always)]
    pub(super) unsafe fn pop(size: usize) -> *mut u8 {
        unsafe {
            if let Some(bin) = bin(size) {
                let head = (*bin).head;
                if !head.is_null() {
                    (*bin).head = head.cast::<*mut u8>().read();
                    (*bin).count -= 1;
                    return head;
                }
            }
            ptr::null_mut()
        }
    }

    #[cold]
    #[inline(never)]
    unsafe fn drain(bin: *mut Bin, keep: u32) {
        unsafe {
            while (*bin).count > keep {
                let head = (*bin).head;
                (*bin).head = head.cast::<*mut u8>().read();
                (*bin).count -= 1;
                release(head);
            }
        }
    }

    pub(super) unsafe fn drain_all() -> bool {
        let mut any = false;
        for i in 0..BINS {
            unsafe {
                let bin = (&raw mut CACHE).cast::<Bin>().add(i);
                any |= (*bin).count != 0;
                drain(bin, 0);
            }
        }
        any
    }

    #[inline(always)]
    unsafe fn stash(bin: *mut Bin, cell: *mut u8) {
        unsafe {
            cell.cast::<*mut u8>().write((*bin).head);
            (*bin).head = cell;
            (*bin).count += 1;
        }
    }

    #[cold]
    #[inline(never)]
    unsafe fn flush(bin: *mut Bin, cell: *mut u8) {
        unsafe {
            drain(bin, CAPACITY / 2);
            stash(bin, cell);
        }
    }

    #[inline(always)]
    pub(super) unsafe fn push(cell: *mut u8, size: usize) {
        unsafe {
            let Some(bin) = bin(size) else {
                return release(cell);
            };
            if (*bin).count == CAPACITY {
                return flush(bin, cell);
            }
            stash(bin, cell);
        }
    }
}

#[cold]
#[inline(never)]
unsafe fn exhausted(_size: usize) -> *mut u8 {
    #[cfg(not(idris_rt_checked))]
    unsafe {
        if cache::drain_all() {
            let block = heap::idris_sn_try_alloc(_size);
            if !block.is_null() {
                return block;
            }
        }
    }
    end::oom()
}

#[cfg(idris_rt_checked)]
static mut CELLS_HELD: u64 = 0;

#[cfg(idris_rt_checked)]
#[unsafe(export_name = "idris_rt_cells_held")]
pub(crate) unsafe extern "C" fn cells_held() -> u64 {
    unsafe { CELLS_HELD }
}

#[inline(always)]
pub(super) unsafe fn new_block(size: usize) -> *mut u8 {
    #[cfg(not(idris_rt_checked))]
    unsafe {
        let cached = cache::pop(size);
        if !cached.is_null() {
            return cached;
        }
    }
    let block = unsafe { allocate(size) };
    #[cfg(idris_rt_checked)]
    unsafe {
        CELLS_HELD += 1;
    }
    block
}

#[inline]
pub(crate) unsafe fn free_cell(cell: *mut u8) {
    #[cfg(idris_rt_checked)]
    unsafe {
        // Keep the address reserved. Every subsequent count sees its mark.
        CELLS_HELD -= 1;
        (*cell.cast::<Header>()).info = FREED;
    }
    #[cfg(not(idris_rt_checked))]
    unsafe {
        release(cell)
    }
}

#[inline]
pub(super) unsafe fn free_sized(cell: *mut u8, size: usize) {
    #[cfg(idris_rt_checked)]
    unsafe {
        if heap::idris_sn_size(cell) != class_size(size) {
            end::allocator_failed(c"freeCellSized size class mismatch".as_ptr());
        }
        free_cell(cell);
    }
    #[cfg(not(idris_rt_checked))]
    unsafe {
        cache::push(cell, size)
    }
}
