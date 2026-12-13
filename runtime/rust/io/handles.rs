// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Each handle is a slot number, including the three standard streams.
//! Doubling blocks leave slot addresses stable and permit constant-time
//! lookup. Directory entries and the environment retain their own strings.

use super::{NONE, Str, memory, output, platform, saved, streams::Channel, strings};
use core::{mem, ptr};

pub(super) const ENV: i64 = 3;

#[derive(Clone, Copy)]
pub(super) enum Slot {
    Input,
    Output,
    Error,
    File(*mut Channel),
    Directory(*mut libc::DIR, i64),
    Times(*mut [i64; 6]),
    Owned(*const Str),
    Kept(*const Str),
    Free(i64),
}

const SEED: [Slot; 4] = [
    Slot::Input,
    Slot::Output,
    Slot::Error,
    Slot::Kept(ptr::null()),
];
const SHIFT: u32 = SEED.len().trailing_zeros();
const BLOCKS: usize = (usize::BITS - SHIFT) as usize;
// Handles are local capabilities. Only the entry shard receives the
// three process streams. Other leases may open independent channels.
pub(crate) struct Table {
    seed: [Slot; SEED.len()],
    extra: [*mut Slot; BLOCKS],
    used: usize,
    free: i64,
    pub(super) error: i32,
    pub(crate) process: bool,
}

impl Table {
    pub(crate) const EMPTY: Self = Self {
        seed: [Slot::Free(NONE), Slot::Free(NONE), Slot::Free(NONE), Slot::Kept(ptr::null())],
        extra: [ptr::null_mut(); BLOCKS],
        used: SEED.len(),
        free: NONE,
        error: 0,
        process: false,
    };

    pub(crate) fn claim_process(&mut self) {
        self.seed = SEED;
        self.process = true;
    }
}

#[inline]
pub(super) unsafe fn table() -> *mut Table {
    unsafe { &raw mut (*memory::current()).io }
}

// The highest bit of a non-seed index names its block; the rest name
// its slot within the block. The caller bounds i by the table length.
unsafe fn at(i: usize) -> *mut Slot {
    unsafe {
        if i < SEED.len() {
            return (&raw mut (*table()).seed).cast::<Slot>().add(i);
        }
        let shift = i.ilog2();
        let block = *(&raw const (*table()).extra)
            .cast::<*mut Slot>()
            .add((shift - SHIFT) as usize);
        block.add(i - (1 << shift))
    }
}

pub(super) unsafe fn slot(handle: i64) -> Slot {
    unsafe {
        if (handle as usize) < (*table()).used {
            *at(handle as usize)
        } else {
            Slot::Free(NONE)
        }
    }
}

pub(super) unsafe fn new_slot(item: Slot) -> i64 {
    unsafe {
        let t = table();
        let i = if let Slot::Free(next) = slot((*t).free)
            && (*t).free != NONE
        {
            let free = (*t).free as usize;
            (*t).free = next;
            free
        } else {
            let n = (*t).used;
            if n.is_power_of_two() {
                let Some(size) = n.checked_mul(mem::size_of::<Slot>()) else {
                    crate::end::oom()
                };
                let block = memory::allocate(size).cast();
                *(&raw mut (*t).extra)
                    .cast::<*mut Slot>()
                    .add((n.ilog2() - SHIFT) as usize) = block;
            }
            (*t).used = n + 1;
            n
        };
        at(i).write(item);
        i as i64
    }
}

pub(super) unsafe fn keep(handle: i64, text: *const Str) {
    unsafe {
        if let Slot::Kept(old) = slot(handle)
            && !old.is_null()
        {
            memory::drop_leaf(old.cast_mut().cast());
        }
        at(handle as usize).write(Slot::Kept(text));
    }
}

pub(super) unsafe fn new_directory(dir: *mut libc::DIR) -> i64 {
    unsafe {
        let handle = new_slot(Slot::Directory(dir, NONE));
        let entry = new_slot(Slot::Kept(ptr::null()));
        at(handle as usize).write(Slot::Directory(dir, entry));
        handle
    }
}

unsafe fn release(item: Slot) -> Result<i32, i32> {
    unsafe {
        match item {
            Slot::File(channel) => return Channel::close(channel),
            Slot::Directory(dir, _) => {
                saved(platform::close_directory(dir));
            }
            Slot::Times(p) => memory::release(p.cast()),
            Slot::Owned(s) | Slot::Kept(s) if !s.is_null() => {
                memory::drop_leaf(s.cast_mut().cast())
            }
            _ => {}
        }
        Ok(0)
    }
}

unsafe fn free(handle: i64, item: Slot) -> Result<i32, i32> {
    unsafe {
        let t = table();
        at(handle as usize).write(Slot::Free((*t).free));
        (*t).free = handle;
        release(item)
    }
}

pub(super) unsafe fn close(handle: i64, item: Slot) -> i64 {
    unsafe {
        let child = matches!(item, Slot::File(c) if (*c).is_pipe());
        let result = free(handle, item);
        if let Slot::Directory(_, entry) = item {
            let _ = free(entry, slot(entry));
        }
        if !child {
            output::check_pipe(result.map(|_| ()));
        }
        saved(result).map_or(NONE, i64::from)
    }
}

pub(crate) unsafe fn release_handles() {
    unsafe {
        let t = table();
        for i in 0..(*t).used {
            let _ = release(*at(i));
        }
        let mut first = SEED.len();
        while first < (*t).used {
            memory::release(at(first).cast());
            first *= 2;
        }
        (*t).seed = Table::EMPTY.seed;
        (*t).used = SEED.len();
        (*t).free = NONE;
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_handle_holds_string(handle: i64) -> bool {
    matches!(unsafe { slot(handle) }, Slot::Kept(_) | Slot::Owned(_))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_handle_string(handle: i64) -> *const Str {
    unsafe {
        match slot(handle) {
            Slot::Owned(s) | Slot::Kept(s) if !s.is_null() => {
                memory::inc_cell(s.cast_mut().cast());
                s
            }
            _ => strings::alloc(0, 0),
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_handle_free(handle: i64) {
    unsafe {
        let item = slot(handle);
        match item {
            Slot::File(_) | Slot::Directory(_, _) | Slot::Times(_) | Slot::Owned(_) => {
                close(handle, item);
            }
            _ => {}
        }
    }
}
