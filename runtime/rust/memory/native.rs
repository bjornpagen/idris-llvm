// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Shard-local reuse over a single snmalloc heap.

use super::heap::{self, current};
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
    let block = unsafe { heap::idris_sn_try_alloc((*current()).allocator, size) };
    if block.is_null() {
        return unsafe { exhausted(size) };
    }
    block
}

#[unsafe(export_name = "idris_rt_release")]
pub(crate) unsafe extern "C" fn release(block: *mut u8) {
    unsafe { heap::idris_sn_dealloc((*current()).allocator, block) }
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
pub(super) mod cache {
    use super::{current, heap, release};
    use core::ptr;

    const CAPACITY: u32 = 4096;
    const BINS: usize = 16;

    #[derive(Clone, Copy)]
    pub(in crate::memory) struct Bin {
        head: *mut u8,
        count: u32,
    }

    pub(in crate::memory) type Bins = [Bin; BINS];
    pub(in crate::memory) const EMPTY: Bins = [Bin {
        head: ptr::null_mut(),
        count: 0,
    }; BINS];

    #[inline(always)]
    unsafe fn bin(size: usize) -> Option<*mut Bin> {
        let index = size.wrapping_sub(1) / size_of::<usize>();
        if index < BINS {
            Some(unsafe { (&raw mut (*current()).bins).cast::<Bin>().add(index) })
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

    pub(in crate::memory) unsafe fn drain_all() {
        let bins = unsafe { &raw mut (*current()).bins };
        for i in 0..BINS {
            unsafe {
                let bin = bins.cast::<Bin>().add(i);
                drain(bin, 0);
            }
        }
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
            // A transferred cell must go through snmalloc's remote queue.
            if !heap::idris_sn_same_origin(current().cast(), cell) {
                return release(cell);
            }
            if (*bin).count == CAPACITY {
                return flush(bin, cell);
            }
            stash(bin, cell);
        }
    }
}

#[cold]
#[inline(never)]
unsafe fn exhausted(size: usize) -> *mut u8 {
    unsafe {
        #[cfg(not(idris_rt_checked))]
        cache::drain_all();
        heap::drain();
        let block = heap::idris_sn_try_alloc((*current()).allocator, size);
        if !block.is_null() {
            return block;
        }
    }
    end::oom()
}

#[cfg(idris_rt_checked)]
use core::sync::atomic::{AtomicU64, Ordering};

#[cfg(idris_rt_checked)]
static CELLS_HELD: AtomicU64 = AtomicU64::new(0);

#[cfg(idris_rt_checked)]
#[unsafe(export_name = "idris_rt_cells_held")]
pub(crate) unsafe extern "C" fn cells_held() -> u64 {
    CELLS_HELD.load(Ordering::Relaxed)
}

// Every count and tag is a valid live value. The checked allocator keeps
// the cell's original size class just before its header and clears that
// word on quarantine. The extra word never enters the size comparison.
#[cfg(idris_rt_checked)]
#[inline]
pub(super) unsafe fn cell_class(cell: *mut u8) -> usize {
    let size = unsafe { cell.cast::<usize>().sub(1).read() };
    if size == 0 {
        end::count_of_dead_cell();
    }
    size
}

#[inline(always)]
pub(super) unsafe fn new_block(size: usize) -> *mut u8 {
    #[cfg(not(idris_rt_checked))]
    unsafe {
        let cached = cache::pop(size);
        if cached.is_null() {
            allocate(size)
        } else {
            cached
        }
    }
    #[cfg(idris_rt_checked)]
    unsafe {
        let class = class_size(size);
        if class < size || class == 0 {
            end::oom();
        }
        let bytes = class
            .checked_add(size_of::<usize>())
            .unwrap_or_else(|| end::oom());
        let base = allocate(bytes).cast::<usize>();
        base.write(class);
        CELLS_HELD.fetch_add(1, Ordering::Relaxed);
        base.add(1).cast()
    }
}

#[inline]
pub(crate) unsafe fn grow_cell(cell: *mut u8, size: usize) -> *mut u8 {
    #[cfg(not(idris_rt_checked))]
    unsafe {
        reallocate(cell, size)
    }
    #[cfg(idris_rt_checked)]
    unsafe {
        let held = cell_class(cell);
        if held == class_size(size) {
            return cell;
        }
        let moved = new_block(size);
        ptr::copy_nonoverlapping(cell, moved, held.min(size));
        free_cell(cell);
        moved
    }
}

#[inline]
pub(crate) unsafe fn free_cell(cell: *mut u8) {
    #[cfg(idris_rt_checked)]
    unsafe {
        cell.cast::<usize>().sub(1).write(0);
        CELLS_HELD.fetch_sub(1, Ordering::Relaxed);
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
        if cell_class(cell) != class_size(size) {
            end::allocator_failed(c"freeCellSized size class mismatch".as_ptr());
        }
        free_cell(cell);
    }
    #[cfg(not(idris_rt_checked))]
    unsafe {
        cache::push(cell, size)
    }
}
