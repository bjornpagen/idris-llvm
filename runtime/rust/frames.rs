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

#[repr(C)]
pub(crate) struct Stack {
    top: *mut u8,
    limit: *mut u8,
    newest: *mut Chunk,
    spare: *mut Chunk,
}

pub(crate) const EMPTY: Stack = Stack {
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
            s.spare = (*spare).older;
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
        s.limit = end;
        let first = chunk.add(1).cast::<u8>();
        s.top = first.add(frame);
        first
    }
}

// The oldest chunk stays active when emptied. The spare is the chunk that
// growth from here would take, so a repeated descent needs no more memory.
// Wasm takes back only its top block, so it keeps every spare, linked.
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
        s.limit = (*older).end;
        s.top = (*chunk).older_top;
        if cfg!(not(target_arch = "wasm64")) && !s.spare.is_null() {
            memory::release(s.spare.cast());
            s.spare = null_mut();
        }
        (*chunk).older = s.spare;
        s.spare = chunk;
    }
}

#[inline(always)]
unsafe fn push_on(s: &mut Stack, bytes: i64) -> *mut u8 {
    unsafe {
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

#[inline(always)]
unsafe fn pop_on(s: &mut Stack, bytes: i64) {
    unsafe {
        s.top = s.top.wrapping_sub(bytes as usize);
        if s.top == s.newest.wrapping_add(1).cast() {
            retire(s);
        }
    }
}

// Single unified cold fallback for multi-shard accesses and chunk growth or
// retirement so inlined frame push/pop emit only one cold call stub per site.
#[cfg(not(target_arch = "wasm64"))]
#[cold]
#[inline(never)]
unsafe fn push_slow(bytes: i64) -> *mut u8 {
    unsafe { push_on(&mut *active(), bytes) }
}

#[cfg(not(target_arch = "wasm64"))]
#[cold]
#[inline(never)]
unsafe fn top_multi() -> *mut u8 {
    unsafe { (*active()).top }
}

#[cfg(not(target_arch = "wasm64"))]
#[cold]
#[inline(never)]
unsafe fn pop_slow(bytes: i64) {
    unsafe { pop_on(&mut *active(), bytes) }
}

// The compiler supplies matching sizes in LIFO order. No frame spans chunks.
#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub unsafe extern "C" fn idris_rt_frame_push(bytes: i64) -> *mut u8 {
    #[cfg(not(target_arch = "wasm64"))]
    unsafe {
        let frame = bytes as usize;
        if let Some(local) = crate::platform::local::sole() {
            let s = &mut (*local.cast::<memory::Local>()).frames;
            let base = s.top;
            if frame <= s.limit.addr() - base.addr() {
                s.top = base.wrapping_add(frame);
                return base;
            }
        }
        push_slow(bytes)
    }
    #[cfg(target_arch = "wasm64")]
    unsafe {
        push_on(&mut *active(), bytes)
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub unsafe extern "C" fn idris_rt_frame_top() -> *mut u8 {
    #[cfg(not(target_arch = "wasm64"))]
    if let Some(local) = crate::platform::local::sole() {
        return unsafe { (*local.cast::<memory::Local>()).frames.top };
    } else {
        return unsafe { top_multi() };
    }
    #[cfg(target_arch = "wasm64")]
    unsafe {
        (*active()).top
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub unsafe extern "C" fn idris_rt_frame_pop(bytes: i64) {
    #[cfg(not(target_arch = "wasm64"))]
    unsafe {
        if let Some(local) = crate::platform::local::sole() {
            let s = &mut (*local.cast::<memory::Local>()).frames;
            let next = s.top.wrapping_sub(bytes as usize);
            if next != s.newest.wrapping_add(1).cast() {
                s.top = next;
                return;
            }
        }
        pop_slow(bytes);
    }
    #[cfg(target_arch = "wasm64")]
    unsafe {
        pop_on(&mut *active(), bytes)
    }
}

// Both hosts clear every link before the next execution starts.
pub(crate) unsafe fn release() {
    unsafe {
        let s = &mut *active();
        for mut chunk in [s.spare, s.newest] {
            while !chunk.is_null() {
                let older = (*chunk).older;
                memory::release(chunk.cast());
                chunk = older;
            }
        }
        *s = EMPTY;
    }
}
