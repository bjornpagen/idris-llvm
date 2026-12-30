// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Shard-local reuse over a single snmalloc heap.

use super::heap::{self, Local, current};
use crate::end;
use core::{alloc::{GlobalAlloc, Layout}, ptr};

#[global_allocator]
static ALLOCATOR: Managed = Managed;

struct Managed;

unsafe impl GlobalAlloc for Managed {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > align_of::<usize>() { ptr::null_mut() } else { unsafe { allocate(layout.size()) } }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, _: Layout) { unsafe { release(ptr) } }
    unsafe fn realloc(&self, ptr: *mut u8, _: Layout, size: usize) -> *mut u8 { unsafe { reallocate(ptr, size) } }
}

#[inline]
pub(crate) fn class_size(size: usize) -> usize { unsafe { heap::idris_sn_round(size) } }

#[unsafe(export_name = "idris_rt_allocate")]
pub(crate) unsafe extern "C" fn allocate(size: usize) -> *mut u8 { unsafe { allocate_on(current(), size) } }

#[inline(never)]
#[cold]
unsafe fn allocate_on(local: *mut Local, size: usize) -> *mut u8 {
    let block = unsafe { heap::idris_sn_try_alloc((*local).allocator, size) };
    if block.is_null() { unsafe { exhausted(size) } } else { block }
}

#[unsafe(export_name = "idris_rt_release")]
pub(crate) unsafe extern "C" fn release(block: *mut u8) { unsafe { release_on(current(), block) } }

#[inline]
unsafe fn release_on(local: *mut Local, block: *mut u8) { unsafe { heap::idris_sn_dealloc((*local).allocator, block) } }

pub(crate) unsafe fn reallocate(block: *mut u8, size: usize) -> *mut u8 {
    unsafe {
        let held = heap::idris_sn_size(block);
        if class_size(size) == held { return block; }
        let moved = allocate(size);
        ptr::copy_nonoverlapping(block, moved, held.min(size));
        release(block);
        moved
    }
}

#[cfg(not(idris_rt_checked))]
pub(super) mod cache {
    use super::{Local, current, heap, release_on};
    use crate::memory::counting::idris_rt_last_maybe_cell;
    use core::ptr;

    const BINS: usize = 16;

    #[inline(always)]
    pub(super) const fn capacity_for(index: usize) -> u32 { if index <= 7 { 16_384 } else { 8_192 } }

    #[derive(Clone, Copy)]
    pub(in crate::memory) struct Bin { head: *mut u8, pub(super) count: u32 }

    pub(in crate::memory) type Bins = [Bin; BINS];
    pub(in crate::memory) const EMPTY: Bins = [Bin { head: ptr::null_mut(), count: 0 }; BINS];

    #[inline(always)]
    unsafe fn bin(local: *mut Local, size: usize) -> Option<(*mut Bin, u32)> {
        let index = size.wrapping_sub(1) / size_of::<usize>();
        (index < BINS).then(|| (unsafe { (&raw mut (*local).bins).cast::<Bin>().add(index) }, capacity_for(index)))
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

    #[inline(always)]
    pub(in crate::memory) unsafe fn free_spine(mut cell: *mut u8, next_off: usize, size: usize) -> bool {
        let Some(local) = heap::sole() else { return false };
        let Some((bin, cap)) = (unsafe { bin(local, size) }) else { return false };
        unsafe {
            let (mut head, mut count) = ((*bin).head, (*bin).count);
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
                if !idris_rt_last_maybe_cell(next) { break; }
                cell = next;
            }
            (*bin).head = head;
            (*bin).count = count;
        }
        true
    }

    pub(in crate::memory) unsafe fn drain_all() {
        let local = unsafe { current() };
        let bins = unsafe { &raw mut (*local).bins };
        for i in 0..BINS { unsafe { drain(local, bins.cast::<Bin>().add(i), 0); } }
    }

    #[inline(always)]
    unsafe fn stash(bin: *mut Bin, cell: *mut u8) {
        unsafe {
            let (head, count) = ((*bin).head, (*bin).count);
            cell.cast::<*mut u8>().write(head);
            (*bin).head = cell;
            (*bin).count = count + 1;
        }
    }

    #[cold]
    #[inline(never)]
    unsafe fn push_slow(cell: *mut u8, size: usize) {
        unsafe {
            let local = match heap::sole() {
                Some(l) => l,
                None => {
                    let l = current();
                    if !heap::idris_sn_same_origin(l.cast(), cell) { return release_on(l, cell); }
                    l
                }
            };
            let Some((bin, cap)) = bin(local, size) else { return release_on(local, cell); };
            if (*bin).count == cap { drain(local, bin, cap / 2); }
            stash(bin, cell);
        }
    }

    #[inline(always)]
    pub(super) unsafe fn push(cell: *mut u8, size: usize) {
        if let Some(local) = heap::sole()
            && let Some((bin, cap)) = unsafe { bin(local, size) }
            && unsafe { (*bin).count } < cap
        {
            unsafe { stash(bin, cell) };
            return;
        }
        unsafe { push_slow(cell, size) }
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
        if !block.is_null() { return block; }
    }
    end::oom()
}

#[cfg(idris_rt_checked)]
use core::sync::atomic::{AtomicU64, Ordering};

#[cfg(idris_rt_checked)]
static CELLS_HELD: AtomicU64 = AtomicU64::new(0);

#[cfg(idris_rt_checked)]
#[unsafe(export_name = "idris_rt_cells_held")]
pub(crate) unsafe extern "C" fn cells_held() -> u64 { CELLS_HELD.load(Ordering::Relaxed) }

#[cfg(idris_rt_checked)]
const CAF_WALKED: usize = 1 << (usize::BITS - 1);

#[cfg(idris_rt_checked)]
#[inline]
pub(super) unsafe fn cell_class(cell: *mut u8) -> usize {
    let size = unsafe { cell.cast::<usize>().sub(1).read() } & !CAF_WALKED;
    if size == 0 { end::count_of_dead_cell(); }
    size
}

#[cfg(idris_rt_checked)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_caf_enter(cell: *mut u8) -> bool {
    unsafe {
        if (*cell.cast::<super::Header>()).count == 0 { return true; }
        let slot = cell.cast::<usize>().sub(1);
        let word = slot.read();
        if word == 0 { end::count_of_dead_cell(); }
        if word & CAF_WALKED != 0 { return false; }
        slot.write(word | CAF_WALKED);
        true
    }
}

#[cfg(not(idris_rt_checked))]
#[cold]
#[inline(never)]
unsafe fn new_block_slow(size: usize) -> *mut u8 {
    unsafe {
        if let Some(local) = heap::sole() { return allocate_on(local, size); }
        let local = current();
        let cached = cache::pop(local, size);
        if cached.is_null() { allocate_on(local, size) } else { cached }
    }
}

#[inline(always)]
pub(super) unsafe fn new_block(size: usize) -> *mut u8 {
    #[cfg(not(idris_rt_checked))]
    unsafe {
        if let Some(local) = heap::sole() {
            let cached = cache::pop(local, size);
            if !cached.is_null() { return cached; }
        }
        new_block_slow(size)
    }
    #[cfg(idris_rt_checked)]
    unsafe {
        let class = class_size(size);
        if class < size || class == 0 || class & CAF_WALKED != 0 { end::oom(); }
        let bytes = class.checked_add(size_of::<usize>()).unwrap_or_else(|| end::oom());
        let base = allocate(bytes).cast::<usize>();
        base.write(class);
        CELLS_HELD.fetch_add(1, Ordering::Relaxed);
        base.add(1).cast()
    }
}

#[inline]
pub(crate) unsafe fn free_cell(cell: *mut u8) {
    #[cfg(idris_rt_checked)]
    unsafe { cell.cast::<usize>().sub(1).write(0); CELLS_HELD.fetch_sub(1, Ordering::Relaxed); }
    #[cfg(not(idris_rt_checked))]
    unsafe { release(cell) }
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
    unsafe { cache::push(cell, size) }
}

#[repr(C)]
pub struct AllocStats {
    pub committed_chunk_bytes: u64,
    pub peak_committed_chunk_bytes: u64,
    pub cached_bin_bytes: u64,
    pub checked_cells_held: u64,
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_alloc_stats(out: *mut AllocStats) {
    if out.is_null() { return; }
    let (mut committed, mut peak) = (0usize, 0usize);
    unsafe { heap::idris_sn_commit_stats(&raw mut committed, &raw mut peak); }
    #[cfg(not(idris_rt_checked))]
    let (cached_bin_bytes, checked_cells_held) = {
        let mut sum: u64 = 0;
        let local = unsafe { current() };
        if !local.is_null() {
            for (i, b) in unsafe { &(*local).bins }.iter().enumerate() {
                sum = sum.saturating_add((b.count as u64).saturating_mul(((i + 1) * size_of::<usize>()) as u64));
            }
        }
        (sum, 0)
    };
    #[cfg(idris_rt_checked)]
    let (cached_bin_bytes, checked_cells_held) = (0, CELLS_HELD.load(Ordering::Relaxed));
    unsafe {
        out.write(AllocStats {
            committed_chunk_bytes: committed as u64,
            peak_committed_chunk_bytes: peak as u64,
            cached_bin_bytes,
            checked_cells_held,
        });
    }
}
