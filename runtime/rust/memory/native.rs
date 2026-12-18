// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Shard-local reuse over a single snmalloc heap.

use super::heap::{self, Local, current};
use crate::end;
use core::ptr;
use core::alloc::{GlobalAlloc, Layout};

#[global_allocator]
static ALLOCATOR: Managed = Managed;

struct Managed;

// Core alloc collections belong to the creating shard. Only word-aligned
// values cross the compiler boundary. Over-aligned layouts may be refused.
unsafe impl GlobalAlloc for Managed {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > align_of::<usize>() {
            ptr::null_mut()
        } else {
            unsafe { allocate(layout.size()) }
        }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, _: Layout) {
        unsafe { release(ptr) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, _: Layout, size: usize) -> *mut u8 {
        unsafe { reallocate(ptr, size) }
    }
}

#[inline]
pub(crate) fn class_size(size: usize) -> usize {
    unsafe { heap::idris_sn_round(size) }
}

#[unsafe(export_name = "idris_rt_allocate")]
pub(crate) unsafe extern "C" fn allocate(size: usize) -> *mut u8 {
    unsafe { allocate_on(current(), size) }
}

// Cache misses already hold the worker's context. Keep the allocator
// call and retry off a cache hit's stack.
#[inline(never)]
#[cold]
unsafe fn allocate_on(local: *mut Local, size: usize) -> *mut u8 {
    let block = unsafe { heap::idris_sn_try_alloc((*local).allocator, size) };
    if block.is_null() {
        return unsafe { exhausted(size) };
    }
    block
}

#[unsafe(export_name = "idris_rt_release")]
pub(crate) unsafe extern "C" fn release(block: *mut u8) {
    unsafe { release_on(current(), block) }
}

#[inline]
unsafe fn release_on(local: *mut Local, block: *mut u8) {
    unsafe { heap::idris_sn_dealloc((*local).allocator, block) }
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
// snmalloc verifies that this preserves the physical size class. Bins are
// lazily populated from freed cells and drained completely before OOM.
#[cfg(not(idris_rt_checked))]
pub(super) mod cache {
    use super::{Local, current, heap, release_on};
    use core::ptr;

    const BINS: usize = 16;

    #[inline(always)]
    pub(super) const fn capacity_for(index: usize) -> u32 {
        // Keep hot small bins (8..32 B) within L2 cache (~128-512 KiB each)
        // and larger bins (40..128 B) at 4,096 cells so recycling avoids
        // snmalloc thrashing without inflating DRAM footprint or L2/L3 pressure.
        if index <= 3 {
            16_384
        } else {
            4_096
        }
    }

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
    unsafe fn bin(local: *mut Local, size: usize) -> Option<(*mut Bin, u32)> {
        let index = size.wrapping_sub(1) / size_of::<usize>();
        if index < BINS {
            Some((
                unsafe { (&raw mut (*local).bins).cast::<Bin>().add(index) },
                capacity_for(index),
            ))
        } else {
            None
        }
    }

    #[inline(always)]
    pub(super) unsafe fn pop(local: *mut Local, size: usize) -> *mut u8 {
        unsafe {
            if let Some((bin, _)) = bin(local, size) {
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
    unsafe fn drain(local: *mut Local, bin: *mut Bin, keep: u32) {
        unsafe {
            while (*bin).count > keep {
                let head = (*bin).head;
                (*bin).head = head.cast::<*mut u8>().read();
                (*bin).count -= 1;
                release_on(local, head);
            }
        }
    }

    // Release a null-niched linear spine whose sole managed field is its
    // self-link at `next_off`. Keeps the sole-shard bin head/count in
    // registers across the entire chain.
    #[inline(always)]
    pub(in crate::memory) unsafe fn free_spine(
        mut cell: *mut u8,
        next_off: usize,
        size: usize,
    ) -> bool {
        let Some(local) = heap::sole() else {
            return false;
        };
        let Some((bin, cap)) = (unsafe { bin(local, size) }) else {
            return false;
        };
        unsafe {
            let mut head = (*bin).head;
            let mut count = (*bin).count;
            loop {
                let next = cell.add(next_off).cast::<*mut u8>().read();
                if count == cap {
                    (*bin).head = head;
                    (*bin).count = count;
                    drain(local, bin, cap / 2);
                    head = (*bin).head;
                    count = (*bin).count;
                }
                cell.cast::<*mut u8>().write(head);
                head = cell;
                count += 1;
                if next.is_null() {
                    break;
                }
                let rc = next.cast::<u32>().read();
                if rc == 1 {
                    cell = next;
                    continue;
                }
                if rc.wrapping_sub(2) < u32::MAX - 2 {
                    next.cast::<u32>().write(rc - 1);
                }
                break;
            }
            (*bin).head = head;
            (*bin).count = count;
        }
        true
    }

    pub(in crate::memory) unsafe fn drain_all() {
        let local = unsafe { current() };
        let bins = unsafe { &raw mut (*local).bins };
        for i in 0..BINS {
            unsafe {
                let bin = bins.cast::<Bin>().add(i);
                drain(local, bin, 0);
            }
        }
    }

    #[inline(always)]
    unsafe fn stash(bin: *mut Bin, cell: *mut u8) {
        unsafe {
            let head = (*bin).head;
            let count = (*bin).count;
            cell.cast::<*mut u8>().write(head);
            (*bin).head = cell;
            (*bin).count = count + 1;
        }
    }

    #[cold]
    #[inline(never)]
    unsafe fn flush(local: *mut Local, bin: *mut Bin, cell: *mut u8, cap: u32) {
        unsafe {
            drain(local, bin, cap / 2);
            stash(bin, cell);
        }
    }

    #[cold]
    #[inline(never)]
    unsafe fn release_on_cold(local: *mut Local, cell: *mut u8) {
        unsafe { release_on(local, cell) }
    }

    #[cold]
    #[inline(never)]
    unsafe fn push_multi(cell: *mut u8, size: usize) {
        unsafe {
            let local = current();
            let Some((bin, cap)) = bin(local, size) else {
                return release_on(local, cell);
            };
            // A transferred cell must go through snmalloc's remote queue.
            if !heap::idris_sn_same_origin(local.cast(), cell) {
                return release_on(local, cell);
            }
            if (*bin).count == cap {
                return flush(local, bin, cell, cap);
            }
            stash(bin, cell);
        }
    }

    #[inline(always)]
    pub(super) unsafe fn push(cell: *mut u8, size: usize) {
        // When `sole()` is `Some(local)`, no second shard has ever attached,
        // so every live cell in the heap shares this shard's origin.
        if let Some(local) = heap::sole() {
            unsafe {
                let Some((bin, cap)) = bin(local, size) else {
                    return release_on_cold(local, cell);
                };
                if (*bin).count == cap {
                    return flush(local, bin, cell, cap);
                }
                stash(bin, cell);
            }
            return;
        }
        unsafe { push_multi(cell, size) }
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

#[cfg(not(idris_rt_checked))]
#[cold]
#[inline(never)]
unsafe fn new_block_multi(size: usize) -> *mut u8 {
    unsafe {
        let local = current();
        let cached = cache::pop(local, size);
        if cached.is_null() {
            allocate_on(local, size)
        } else {
            cached
        }
    }
}

#[inline(always)]
pub(super) unsafe fn new_block(size: usize) -> *mut u8 {
    #[cfg(not(idris_rt_checked))]
    unsafe {
        if let Some(local) = heap::sole() {
            let cached = cache::pop(local, size);
            if cached.is_null() {
                allocate_on(local, size)
            } else {
                cached
            }
        } else {
            new_block_multi(size)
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
