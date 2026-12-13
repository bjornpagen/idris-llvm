// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A headerless frame stack belongs to one active execution context.
//! Only chunks carry links. Popping a frame subtracts its compiler-known size.

use crate::memory;
use core::{mem::size_of, ptr::null_mut};

#[repr(C)]
struct Chunk {
    older: *mut Chunk,
    older_top: *mut u8,
    end: *mut u8,
}

pub(crate) struct Stack {
    first: *mut u8,
    top: *mut u8,
    limit: *mut u8,
    newest: *mut Chunk,
    spare: *mut Chunk,
}

pub(crate) const EMPTY: Stack = Stack {
    first: null_mut(),
    top: null_mut(),
    limit: null_mut(),
    newest: null_mut(),
    spare: null_mut(),
};

#[inline(always)]
unsafe fn active() -> *mut Stack {
    #[cfg(target_arch = "wasm64")]
    {
        // A synchronous instance admits exactly one call at a time.
        static mut STACK: Stack = EMPTY;
        &raw mut STACK
    }
    #[cfg(not(target_arch = "wasm64"))]
    unsafe {
        &raw mut (*memory::current()).frames
    }
}

unsafe fn capacity(chunk: *mut Chunk) -> usize {
    unsafe { (*chunk).end.addr() - chunk.addr() }
}

#[cold]
#[inline(never)]
unsafe fn grow(s: &mut Stack, frame: usize) -> *mut u8 {
    unsafe {
        let header = size_of::<Chunk>();
        let (chunk, end) = if !s.spare.is_null() && capacity(s.spare) - header >= frame {
            let spare = s.spare;
            s.spare = null_mut();
            (spare, (*spare).end)
        } else {
            let older = if s.newest.is_null() {
                0
            } else {
                capacity(s.newest)
            };
            let (base, bytes) = memory::chunk(older, frame, header);
            (base.cast(), base.add(bytes))
        };
        chunk.write(Chunk {
            older: s.newest,
            older_top: s.top,
            end,
        });
        s.newest = chunk;
        s.first = chunk.add(1).cast();
        s.limit = end;
        s.top = s.first.add(frame);
        s.first
    }
}

// The oldest chunk stays active when emptied. Keep only the largest spare.
#[cold]
#[inline(never)]
unsafe fn retire(s: &mut Stack) {
    unsafe {
        let chunk = s.newest;
        let older = (*chunk).older;
        if older.is_null() {
            return;
        }
        s.newest = older;
        s.first = older.add(1).cast();
        s.limit = (*older).end;
        s.top = (*chunk).older_top;
        if s.spare.is_null() {
            s.spare = chunk;
        } else if capacity(s.spare) >= capacity(chunk) {
            memory::release(chunk.cast());
        } else {
            memory::release(s.spare.cast());
            s.spare = chunk;
        }
    }
}

// The compiler supplies matching sizes in LIFO order. No frame spans chunks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_frame_push(bytes: i64) -> *mut u8 {
    unsafe {
        let s = &mut *active();
        let frame = bytes as usize;
        let base = s.top;
        // A pristine stack has two null addresses and zero available bytes.
        if frame > s.limit.addr() - base.addr() {
            return grow(s, frame);
        }
        s.top = base.wrapping_add(frame);
        base
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_frame_top() -> *mut u8 {
    unsafe { (*active()).top }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_frame_pop(bytes: i64) {
    unsafe {
        let s = &mut *active();
        s.top = s.top.wrapping_sub(bytes as usize);
        if s.top == s.first && !s.newest.is_null() {
            retire(s);
        }
    }
}

// Both hosts clear every link before the next execution starts.
pub(crate) unsafe fn release() {
    unsafe {
        let s = &mut *active();
        if !s.spare.is_null() {
            memory::release(s.spare.cast());
        }
        let mut chunk = s.newest;
        while !chunk.is_null() {
            let older = (*chunk).older;
            memory::release(chunk.cast());
            chunk = older;
        }
        *s = EMPTY;
    }
}
