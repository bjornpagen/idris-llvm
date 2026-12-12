// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! One headerless frame stack for the runner's single active program thread.
//! Only chunks carry links. Popping a frame subtracts its compiler-known size.

use core::{mem::size_of, ptr::null_mut};

#[repr(C)]
struct Allocation {
    base: *mut u8,
    bytes: usize,
}

unsafe extern "C" {
    fn idris_rt_alloc_chunk(older: usize, bytes: usize, overhead: usize) -> Allocation;
    fn idris_rt_arena_close(base: *mut u8);
}

#[repr(C)]
struct Chunk {
    older: *mut Chunk,
    older_top: *mut u8,
    end: *mut u8,
}

struct Stack {
    first: *mut u8,
    top: *mut u8,
    limit: *mut u8,
    newest: *mut Chunk,
    spare: *mut Chunk,
}

const EMPTY: Stack = Stack {
    first: null_mut(),
    top: null_mut(),
    limit: null_mut(),
    newest: null_mut(),
    spare: null_mut(),
};

// Only the program thread uses this stack, including during teardown.
// Heap operations cannot re-enter while a Stack reference is live.
static mut FRAMES: Stack = EMPTY;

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
            let mem = idris_rt_alloc_chunk(older, frame, header);
            (mem.base.cast(), mem.base.add(mem.bytes))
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
            idris_rt_arena_close(chunk.cast());
        } else {
            idris_rt_arena_close(s.spare.cast());
            s.spare = chunk;
        }
    }
}

// The compiler supplies matching sizes in LIFO order. No frame spans chunks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_frame_push(bytes: i64) -> *mut u8 {
    unsafe {
        let s = &mut *(&raw mut FRAMES);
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
    unsafe { FRAMES.top }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_frame_pop(bytes: i64) {
    unsafe {
        let s = &mut *(&raw mut FRAMES);
        s.top = s.top.wrapping_sub(bytes as usize);
        if s.top == s.first && !s.newest.is_null() {
            retire(s);
        }
    }
}

// The runner calls this once the program has returned, before joining its thread.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_release_frames() {
    unsafe {
        let s = &mut *(&raw mut FRAMES);
        if !s.spare.is_null() {
            idris_rt_arena_close(s.spare.cast());
        }
        let mut chunk = s.newest;
        while !chunk.is_null() {
            let older = (*chunk).older;
            idris_rt_arena_close(chunk.cast());
            chunk = older;
        }
        *s = EMPTY;
    }
}
