// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Counted cells and frame chunks use snmalloc on native targets.
//! Each Wasm call owns one linear memory region.

pub(crate) mod buffer;
mod counting;
#[cfg(not(target_arch = "wasm64"))]
mod heap;
#[cfg(not(target_arch = "wasm64"))]
mod native;

pub(crate) use counting::inc_cell;

#[cfg(idris_rt_checked)]
pub(crate) use native::cells_held;
#[cfg(not(target_arch = "wasm64"))]
pub(crate) use {
    crate::end::oom,
    counting::drop_leaf,
    heap::{Local, initialise, reserve_first, current, detach, drain, idris_rt_reactor_attach},
    native::{allocate, class_size, free_cell, grow_cell, reallocate, release},
};
#[cfg(not(target_arch = "wasm64"))]
use {crate::platform::PAGE, native::new_block};

// Wasm reclaims the enclosing region at the end of each call. Raw chunks
// and counted cells share the prefix that makes a top allocation reusable.
#[cfg(target_arch = "wasm64")]
use crate::wasm::{PAGE, allocate as new_block};
#[cfg(target_arch = "wasm64")]
pub(crate) use {
    crate::wasm::{allocate, release, release as free_cell},
    core::arch::wasm64::unreachable as oom,
};

#[repr(C)]
struct Header {
    count: u32,
    info: u32,
}

const _: () = assert!(size_of::<Header>() == size_of::<usize>());

#[inline]
pub(crate) unsafe fn new_cell(size: usize) -> *mut u8 {
    unsafe {
        let cell = new_block(size);
        cell.cast::<Header>().write(Header { count: 1, info: 0 });
        cell
    }
}

// Generated code writes the header. The call stays opaque through per-CGU O3;
// ThinLTO may inline the unchecked small-bin fast path at link time.
#[cfg_attr(idris_rt_checked, inline(never))]
#[cfg_attr(not(idris_rt_checked), expect(unused_attributes))]
#[cfg_attr(not(idris_rt_checked), inline)]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_cell(size: i64) -> *mut u8 {
    unsafe { new_block(size as usize) }
}

pub(crate) unsafe fn chunk(older: usize, bytes: usize, overhead: usize) -> (*mut u8, usize) {
    let Some(need) = bytes.checked_add(overhead) else {
        oom()
    };
    let Some(growth) = older.checked_mul(2) else {
        oom()
    };
    let size = need.max(growth).max(PAGE);
    #[cfg(not(target_arch = "wasm64"))]
    let size = {
        let rounded = class_size(size);
        if rounded < size {
            oom();
        }
        rounded
    };
    (unsafe { allocate(size) }, size)
}
