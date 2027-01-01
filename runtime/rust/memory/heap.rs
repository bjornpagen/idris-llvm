// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! One lazily committed span backs the process heap. Each managed shard
//! holds a lease on a pooled snmalloc allocator with a stable return address.

use crate::{end, platform::{self, PAGE, Placed}};
use core::{ffi::{c_char, c_void}, ptr};

unsafe extern "C" {
    fn idris_sn_granule() -> usize;
    fn idris_sn_entry_size() -> usize;
    fn idris_sn_init(base: *mut u8, bytes: usize, limit: usize);
    fn idris_sn_acquire() -> *mut c_void;
    fn idris_sn_return(local: *mut c_void);
    pub(super) fn idris_sn_drain();
    fn idris_sn_trim(local: *mut c_void);
    pub(super) fn idris_sn_try_alloc(local: *mut c_void, size: usize) -> *mut u8;
    pub(super) fn idris_sn_dealloc(local: *mut c_void, block: *mut u8);
    #[cfg(not(idris_rt_checked))]
    pub(super) fn idris_sn_same_origin(anchor: *const u8, block: *const u8) -> bool;
    pub(super) fn idris_sn_size(block: *mut u8) -> usize;
    pub(super) fn idris_sn_round(size: usize) -> usize;
}

struct Span { cursor: usize, end: usize }
static mut SPAN: Span = Span { cursor: 0, end: 0 };

fn round_up(bytes: usize, align: usize) -> usize { bytes.wrapping_add(align - 1) & !(align - 1) }

unsafe fn reserve(limit: usize) -> bool {
    let granule = unsafe { idris_sn_granule() };
    let alignment = if cfg!(target_os = "ios") { granule } else { 1 << 32 };
    let (mut base, mut available) = platform::heap_span(alignment);
    let address_limit = platform::address_space_limit();
    let entry = unsafe { idris_sn_entry_size() };
    let whole = |bytes: usize| bytes & !(granule - 1);
    let map_size = |bytes: usize| round_up((bytes >> granule.trailing_zeros()) * entry, granule);
    while available > alignment {
        let length = whole(available.min(address_limit));
        let mut map = map_size(length);
        loop {
            let covering = map_size(length + map);
            if covering <= map { break; }
            map = covering;
        }
        let start = round_up(map, alignment);
        if start >= available || map == 0 { return false; }
        let bytes = length.min(whole(available - start));
        let heap = base + start;
        match platform::reserve_at(heap - map, map) {
            Placed::Reserved => unsafe {
                SPAN = Span { cursor: heap, end: heap + bytes };
                idris_sn_init(ptr::with_exposed_provenance_mut(heap - map), map + bytes, limit);
                return true;
            },
            Placed::Refused => return false,
            Placed::Occupied => { available -= alignment; base += alignment; }
        }
    }
    false
}

pub(crate) unsafe fn initialise(limit: usize) -> bool {
    platform::local::initialise(on_exit, || unsafe { reserve(limit) }).is_ok()
}

#[repr(C)]
pub(crate) struct Local {
    pub(crate) frames: crate::frames::Stack,
    pub(crate) allocator: *mut c_void,
    #[cfg(not(idris_rt_checked))]
    pub(super) bins: super::native::cache::Bins,
    pub(crate) activity: crate::start::Activity,
    pub(crate) stack_bytes: usize,
    pub(crate) io: crate::io::Table,
    #[cfg(target_os = "linux")]
    pub(crate) placement: Option<platform::local::Placement>,
    pub(crate) cleanup: Option<unsafe extern "C" fn()>,
}

impl Local {
    pub(crate) const CLOSED: Self = Self {
        frames: crate::frames::EMPTY, allocator: ptr::null_mut(),
        #[cfg(not(idris_rt_checked))] bins: super::native::cache::CLOSED,
        activity: crate::start::Activity { endpoint: ptr::null_mut(), task: 0, live: 0 },
        stack_bytes: 0, io: crate::io::Table::EMPTY,
        #[cfg(target_os = "linux")] placement: None,
        cleanup: None,
    };
}

pub(crate) use platform::local::current;

unsafe fn attach() -> Result<(), i32> {
    unsafe {
        if !platform::local::registered().is_null() { return Ok(()); }
        if platform::local::has_owner() { platform::local::idris_rt_enter_multi(); }
        let allocator = idris_sn_acquire();
        if allocator.is_null() { return Err(libc::ENOMEM); }
        let ctx = idris_sn_try_alloc(allocator, size_of::<Local>()).cast::<Local>();
        if ctx.is_null() { idris_sn_return(allocator); return Err(libc::ENOMEM); }
        ctx.write(Local { allocator, #[cfg(not(idris_rt_checked))] bins: super::native::cache::EMPTY, ..Local::CLOSED });
        if let Err(error) = platform::local::bind(ctx.cast()) {
            idris_sn_dealloc(allocator, ctx.cast());
            idris_sn_return(allocator);
            return Err(error);
        }
    }
    Ok(())
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_reactor_attach() -> i32 {
    if !platform::local::registered().is_null() { return 0; }
    platform::local::initialise(on_exit, || unsafe {
        platform::system_page_size() == PAGE && reserve(platform::commit_limit())
    }).and_then(|()| unsafe { attach() }).err().unwrap_or(0)
}

unsafe extern "C" fn on_exit(raw: *mut c_void) {
    unsafe {
        if platform::local::restore(raw).is_err() { libc::abort(); }
        detach();
    }
}

#[unsafe(export_name = "idris_rt_shard_detach")]
pub(crate) unsafe extern "C" fn detach() {
    unsafe {
        let ctx = platform::local::registered().cast::<Local>();
        if ctx.is_null() { return; }
        if let Some(finish) = (*ctx).cleanup.take() { finish(); }
        if (*ctx).io.process { let _ = crate::io::write_pending(); }
        crate::io::release_handles();
        crate::frames::release();
        #[cfg(not(idris_rt_checked))]
        super::native::cache::drain_all();
        let allocator = (*ctx).allocator;
        if platform::local::unbind().is_err() { libc::abort(); }
        idris_sn_dealloc(allocator, ctx.cast());
        idris_sn_return(allocator);
    }
}

pub(crate) unsafe fn trim() {
    unsafe {
        #[cfg(not(idris_rt_checked))]
        super::native::cache::drain_all();
        idris_sn_trim((*current()).allocator);
    }
}

pub(crate) unsafe fn drain() { unsafe { idris_sn_drain() }; }

unsafe fn take(bytes: usize, alignment: usize) -> *mut u8 {
    let span = unsafe { &mut *(&raw mut SPAN) };
    loop {
        let at = round_up(span.cursor, alignment);
        if at < span.cursor || at > span.end || bytes > span.end - at { return ptr::null_mut(); }
        match platform::reserve_at(at, bytes) {
            Placed::Reserved => { span.cursor = at + bytes; return ptr::with_exposed_provenance_mut(at); }
            Placed::Occupied => span.cursor = at + bytes,
            Placed::Refused => return ptr::null_mut(),
        }
    }
}

pub(crate) unsafe fn reserve_first(bytes: usize) -> *mut u8 { unsafe { take(bytes, PAGE) } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_heap_take(bytes: usize) -> *mut u8 { unsafe { take(bytes, bytes) } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_heap_error(message: *const c_char) -> ! { unsafe { end::allocator_failed(message) } }
