// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A single span for the program thread. Its first mapping belongs to the
//! stack and every later mapping to the allocator. No future page is committed.

use crate::{
    end,
    platform::{self, PAGE, Placed},
};
use core::{ffi::c_char, ptr};

unsafe extern "C" {
    fn idris_sn_granule() -> usize;
    fn idris_sn_entry_size() -> usize;
    fn idris_sn_init(base: *mut u8, bytes: usize, limit: usize);
    pub(super) fn idris_sn_try_alloc(size: usize) -> *mut u8;
    pub(super) fn idris_sn_dealloc(block: *mut u8);
    pub(super) fn idris_sn_size(block: *mut u8) -> usize;
    pub(super) fn idris_sn_round(size: usize) -> usize;

    fn __gmp_set_memory_functions(
        allocate: unsafe extern "C" fn(usize) -> *mut u8,
        resize: unsafe extern "C" fn(*mut u8, usize, usize) -> *mut u8,
        release: unsafe extern "C" fn(*mut u8, usize),
    );
}

unsafe extern "C" fn gmp_allocate(bytes: usize) -> *mut u8 {
    unsafe { super::allocate(bytes) }
}

unsafe extern "C" fn gmp_resize(block: *mut u8, _: usize, bytes: usize) -> *mut u8 {
    unsafe { super::reallocate(block, bytes) }
}

unsafe extern "C" fn gmp_release(block: *mut u8, _: usize) {
    unsafe { super::release(block) }
}

// Apple prefetches a pointer when it shares the enclosing 4 GiB region
// with its storage. Start on that boundary and place the map just below it.
const REGION: usize = 1 << 32;

struct Span {
    cursor: usize,
    end: usize,
}

static mut SPAN: Span = Span { cursor: 0, end: 0 };

fn round_up(bytes: usize, align: usize) -> usize {
    bytes.wrapping_add(align - 1) & !(align - 1)
}

// The flat map covers its own reservation too. Only snmalloc knows the
// granule size and entry layout for the current configuration.
pub(crate) unsafe fn initialise(limit: usize) -> bool {
    let (mut base, mut available) = platform::heap_span(REGION);
    let address_limit = platform::address_space_limit();
    let granule = unsafe { idris_sn_granule() };
    let entry = unsafe { idris_sn_entry_size() };
    let whole = |bytes: usize| bytes & !(granule - 1);
    let map_size = |bytes: usize| round_up((bytes >> granule.trailing_zeros()) * entry, granule);
    while available > REGION {
        let length = whole(available.min(address_limit));
        let mut map = map_size(length);
        loop {
            let covering = map_size(length + map);
            if covering <= map {
                break;
            }
            map = covering;
        }
        let start = round_up(map, REGION);
        if start >= available || map == 0 {
            return false;
        }
        let bytes = length.min(whole(available - start));
        let heap = base + start;
        match platform::reserve_at(heap - map, map) {
            Placed::Reserved => unsafe {
                SPAN = Span {
                    cursor: heap,
                    end: heap + bytes,
                };
                idris_sn_init(
                    ptr::with_exposed_provenance_mut(heap - map),
                    map + bytes,
                    limit,
                );
                __gmp_set_memory_functions(gmp_allocate, gmp_resize, gmp_release);
                return true;
            },
            Placed::Refused => return false,
            Placed::Occupied => {
                available -= REGION;
                base += REGION;
            }
        }
    }
    false
}

// Called before the user thread starts, then under snmalloc's range lock.
unsafe fn take(bytes: usize, alignment: usize) -> *mut u8 {
    let span = unsafe { &mut *(&raw mut SPAN) };
    loop {
        let at = round_up(span.cursor, alignment);
        if at < span.cursor || at > span.end || bytes > span.end - at {
            return ptr::null_mut();
        }
        match platform::reserve_at(at, bytes) {
            Placed::Reserved => {
                span.cursor = at + bytes;
                return ptr::with_exposed_provenance_mut(at);
            }
            Placed::Occupied => span.cursor = at + bytes,
            Placed::Refused => return ptr::null_mut(),
        }
    }
}

pub(crate) unsafe fn reserve_first(bytes: usize) -> *mut u8 {
    unsafe { take(bytes, PAGE) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_heap_take(bytes: usize) -> *mut u8 {
    unsafe { take(bytes, bytes) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_heap_error(message: *const c_char) -> ! {
    unsafe { end::allocator_failed(message) }
}
