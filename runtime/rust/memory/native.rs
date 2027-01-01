// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Shard-local reuse over a single snmalloc heap.

use super::heap::{self, Local, current};
use crate::end;
use core::{alloc::{GlobalAlloc, Layout}, ptr};

// A counted cell's lifetime ends on return to its cache, even if the
// backing allocation remains mapped until the allocator is drained.
#[cfg(feature = "tracy")]
unsafe extern "C" {
    fn idris_trace_cell(cell: *mut u8, bytes: usize);
    fn idris_trace_drop(cell: *mut u8);
}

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
#[cold]
pub(crate) unsafe extern "C" fn allocate(size: usize) -> *mut u8 { unsafe { allocate_on(current(), size) } }

#[inline(always)]
unsafe fn allocate_on(local: *mut Local, size: usize) -> *mut u8 {
    let block = unsafe { heap::idris_sn_try_alloc((*local).allocator, size) };
    if block.is_null() { unsafe { exhausted(size) } } else { block }
}

#[unsafe(export_name = "idris_rt_release")]
pub(crate) unsafe extern "C" fn release(block: *mut u8) { unsafe { release_on(current(), block) } }

#[inline]
unsafe fn release_on(local: *mut Local, block: *mut u8) { unsafe { heap::idris_sn_dealloc((*local).allocator, block) } }

unsafe fn reallocate(block: *mut u8, size: usize) -> *mut u8 {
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
    use crate::platform::local;
    use crate::memory::counting::idris_rt_last_maybe_cell;
    use core::ptr;

    const BINS: usize = 16;

    #[derive(Clone, Copy)]
    pub(in crate::memory) struct Bin { head: *mut u8, room: usize }

    impl Bin {
        #[inline(always)]
        unsafe fn push(&mut self, cell: *mut u8) {
            let next = Self { head: cell, room: self.room - 1 };
            unsafe { cell.cast::<*mut u8>().write(self.head); }
            *self = next;
        }
        #[inline(always)]
        unsafe fn pop(&mut self) -> *mut u8 {
            let head = self.head;
            *self = Self { head: unsafe { head.cast::<*mut u8>().read() }, room: self.room + 1 };
            head
        }
    }

    pub(in crate::memory) type Bins = [Bin; BINS];
    pub(in crate::memory) const CLOSED: Bins = [Bin { head: ptr::null_mut(), room: 0 }; BINS];
    pub(in crate::memory) const EMPTY: Bins = {
        let mut bins = CLOSED;
        let mut i = 0;
        while i < BINS { bins[i].room = if i < BINS / 2 { 16_384 } else { 8_192 }; i += 1; }
        bins
    };

    #[inline(always)]
    unsafe fn bin(local: *mut Local, size: usize) -> Option<(*mut Bin, usize)> {
        let i = size.wrapping_sub(1) / size_of::<usize>();
        (i < BINS).then(|| (unsafe { (&raw mut (*local).bins).cast::<Bin>().add(i) }, EMPTY[i].room))
    }

    #[inline(always)]
    pub(super) unsafe fn pop(local: *mut Local, size: usize) -> *mut u8 {
        match unsafe { bin(local, size) } {
            Some((b, _)) if unsafe { !(*b).head.is_null() } => unsafe { (*b).pop() },
            _ => ptr::null_mut(),
        }
    }

    #[cold]
    #[inline(never)]
    unsafe fn drain(local: *mut Local, bin: *mut Bin, room: usize) {
        unsafe { while (*bin).room < room { release_on(local, (*bin).pop()); } }
    }

    #[inline(always)]
    pub(in crate::memory) unsafe fn free_spine(mut cell: *mut u8, next_off: usize, size: usize) -> bool {
        let Some(local) = (unsafe { local::sole() }) else { return false };
        let Some((b, cap)) = (unsafe { bin(local, size) }) else { return false };
        unsafe {
            let mut cur = *b;
            loop {
                let next = cell.add(next_off).cast::<*mut u8>().read();
                if cur.room == 0 {
                    *b = cur;
                    drain(local, b, cap / 2);
                    cur = *b;
                }
                #[cfg(feature = "tracy")]
                super::idris_trace_drop(cell);
                cur.push(cell);
                if !idris_rt_last_maybe_cell(next) { break; }
                cell = next;
            }
            *b = cur;
        }
        true
    }

    pub(in crate::memory) unsafe fn drain_all() {
        let local = unsafe { current() };
        let bins = unsafe { (&raw mut (*local).bins).cast::<Bin>() };
        for (i, bin) in EMPTY.iter().enumerate() { unsafe { drain(local, bins.add(i), bin.room); } }
    }

    #[cold]
    #[inline(never)]
    unsafe fn push_slow(cell: *mut u8, size: usize) {
        unsafe {
            let local = match local::sole() {
                Some(l) => l,
                None => {
                    let l = local::current_slow();
                    if !heap::idris_sn_same_origin(l.cast(), cell) { return release_on(l, cell); }
                    l
                }
            };
            let Some((b, cap)) = bin(local, size) else { return release_on(local, cell); };
            if (*b).room == 0 { drain(local, b, cap / 2); }
            (*b).push(cell);
        }
    }

    #[inline(always)]
    pub(super) unsafe fn push(cell: *mut u8, size: usize) {
        if let Some((b, _)) = unsafe { bin(local::cache(), size) } && unsafe { (*b).room } != 0 {
            unsafe { (*b).push(cell) };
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
unsafe fn new_block_slow(size: usize) -> *mut u8 {
    unsafe {
        if let Some(local) = crate::platform::local::sole() { return allocate_on(local, size); }
        let local = crate::platform::local::current_slow();
        let cached = cache::pop(local, size);
        if cached.is_null() { allocate_on(local, size) } else { cached }
    }
}

#[inline(always)]
pub(super) unsafe fn new_block(size: usize) -> *mut u8 {
    let block = unsafe { acquire_block(size) };
    #[cfg(feature = "tracy")]
    unsafe { idris_trace_cell(block, size) };
    block
}

#[inline(always)]
unsafe fn acquire_block(size: usize) -> *mut u8 {
    #[cfg(not(idris_rt_checked))]
    unsafe {
        let cached = cache::pop(crate::platform::local::cache(), size);
        if cached.is_null() { new_block_slow(size) } else { cached }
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
    #[cfg(feature = "tracy")]
    unsafe { idris_trace_drop(cell) };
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
    unsafe {
        #[cfg(feature = "tracy")]
        idris_trace_drop(cell);
        cache::push(cell, size)
    }
}
