// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{NONE, Str, end, memory, platform, saved, streams::{self, Channel}, strings};
use alloc::vec::Vec;
use core::{mem, ptr};

pub(super) const ENV: i64 = 3;

#[derive(Clone, Copy)]
pub(super) enum Slot {
    Input, Output, Error,
    File(*mut Channel),
    Directory(*mut libc::DIR, i64),
    Times(*mut [i64; 6]),
    Owned(*const Str),
    Kept(*const Str),
    Free(i64),
}

const SEED: [Slot; 4] = [Slot::Input, Slot::Output, Slot::Error, Slot::Kept(ptr::null())];

pub(crate) struct Table {
    seed: [Slot; SEED.len()],
    extra: Vec<Slot>,
    free: i64,
    pub(super) error: i32,
    pub(crate) process: bool,
}

impl Table {
    pub(crate) const EMPTY: Self = Self {
        seed: [Slot::Free(NONE), Slot::Free(NONE), Slot::Free(NONE), Slot::Kept(ptr::null())],
        extra: Vec::new(),
        free: NONE,
        error: 0,
        process: false,
    };

    pub(crate) fn claim_process(&mut self) { self.seed = SEED; self.process = true; }
}

#[inline]
pub(super) unsafe fn table() -> *mut Table { unsafe { &raw mut (*memory::current()).io } }

unsafe fn at(i: usize) -> *mut Slot {
    let t = unsafe { &mut *table() };
    if i < SEED.len() { &raw mut t.seed[i] } else { &raw mut t.extra[i - SEED.len()] }
}

pub(super) unsafe fn slot(handle: i64) -> Slot {
    let (t, i) = (unsafe { &*table() }, handle as usize);
    if i < SEED.len() { t.seed[i] } else { t.extra.get(i - SEED.len()).copied().unwrap_or(Slot::Free(NONE)) }
}

pub(super) unsafe fn new_slot(item: Slot) -> i64 {
    unsafe {
        let t = &mut *table();
        if let Slot::Free(next) = slot(t.free) && t.free != NONE {
            let free = t.free;
            t.free = next;
            at(free as usize).write(item);
            return free;
        }
        let i = SEED.len() + t.extra.len();
        t.extra.push(item);
        i as i64
    }
}

pub(super) unsafe fn keep(handle: i64, text: *const Str) {
    unsafe {
        if let Slot::Kept(old) = slot(handle) && !old.is_null() {
            memory::drop_leaf(old.cast_mut().cast());
        }
        at(handle as usize).write(Slot::Kept(text));
    }
}

unsafe fn release(item: Slot) -> Result<i32, i32> {
    unsafe {
        match item {
            Slot::File(channel) => return Channel::close(channel),
            Slot::Directory(dir, _) => { saved(platform::status(libc::closedir(dir))); }
            Slot::Times(p) => memory::release(p.cast()),
            Slot::Owned(s) | Slot::Kept(s) if !s.is_null() => memory::drop_leaf(s.cast_mut().cast()),
            _ => {}
        }
        Ok(0)
    }
}

unsafe fn free(handle: i64, item: Slot) -> Result<i32, i32> {
    unsafe {
        let t = &mut *table();
        at(handle as usize).write(Slot::Free(t.free));
        t.free = handle;
        release(item)
    }
}

pub(super) unsafe fn close(handle: i64, item: Slot) -> i64 {
    unsafe {
        let child = matches!(item, Slot::File(c) if (*c).file.is_pipe());
        let result = free(handle, item);
        if let Slot::Directory(_, entry) = item { let _ = free(entry, slot(entry)); }
        if !child { streams::check_pipe(result.map(|_| ())); }
        saved(result).map_or(NONE, i64::from)
    }
}

pub(crate) unsafe fn release_handles() {
    unsafe {
        let t = &mut *table();
        let seed = mem::replace(&mut t.seed, Table::EMPTY.seed);
        let extra = mem::take(&mut t.extra);
        t.free = NONE;
        for item in seed.into_iter().chain(extra) { let _ = release(item); }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_handle_holds_string(handle: i64) -> bool {
    matches!(unsafe { slot(handle) }, Slot::Kept(_) | Slot::Owned(_))
}

unsafe fn read_string(handle: i64, strict: bool) -> *const Str {
    unsafe {
        match slot(handle) {
            Slot::Owned(s) | Slot::Kept(s) if !s.is_null() => { memory::inc_cell(s.cast_mut().cast()); s }
            _ if strict && !idris_rt_handle_holds_string(handle) => end::crash_cause(7),
            _ => strings::alloc(0, 0),
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_handle_string(handle: i64) -> *const Str { unsafe { read_string(handle, false) } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_handle_get_string(handle: i64) -> *const Str { unsafe { read_string(handle, true) } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_handle_free(handle: i64) {
    unsafe {
        let item = slot(handle);
        if matches!(item, Slot::File(_) | Slot::Directory(_, _) | Slot::Times(_) | Slot::Owned(_)) {
            close(handle, item);
        }
    }
}
