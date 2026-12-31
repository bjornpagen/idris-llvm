// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A headerless frame stack belongs to one active execution context.

use crate::memory;
use core::{mem::size_of, ptr::null_mut};

#[repr(C)]
struct Chunk { older: *mut Chunk, older_top: *mut u8, end: *mut u8 }

#[repr(C)]
pub(crate) struct Stack { top: *mut u8, limit: *mut u8, newest: *mut Chunk, spare: *mut Chunk }

pub(crate) const EMPTY: Stack = Stack { top: null_mut(), limit: null_mut(), newest: null_mut(), spare: null_mut() };

#[inline(always)]
unsafe fn active() -> *mut Stack {
    #[cfg(target_arch = "wasm64")]
    { static mut STACK: Stack = EMPTY; &raw mut STACK }
    #[cfg(not(target_arch = "wasm64"))]
    unsafe { &raw mut (*memory::current()).frames }
}

unsafe fn capacity(chunk: *mut Chunk) -> usize { unsafe { (*chunk).end.addr() - chunk.addr() } }

#[inline(always)]
unsafe fn try_push(s: *mut Stack, frame: usize) -> Option<*mut u8> {
    let base = unsafe { (*s).top };
    if frame > unsafe { (*s).limit.addr() } - base.addr() { return None; }
    unsafe { (*s).top = base.wrapping_add(frame); }
    Some(base)
}

#[cold]
#[inline(never)]
unsafe fn push_slow(frame: usize) -> *mut u8 {
    unsafe {
        let s = &mut *active();
        if let Some(base) = try_push(s, frame) { return base; }
        let header = size_of::<Chunk>();
        let (chunk, end) = if !s.spare.is_null() && capacity(s.spare) - header >= frame {
            let spare = s.spare;
            s.spare = (*spare).older;
            (spare, (*spare).end)
        } else {
            let older = if s.newest.is_null() { 0 } else { capacity(s.newest) };
            let (base, bytes) = memory::chunk(older, frame, header);
            (base.cast(), base.add(bytes))
        };
        chunk.write(Chunk { older: s.newest, older_top: s.top, end });
        s.newest = chunk;
        s.limit = end;
        let first = chunk.add(1).cast::<u8>();
        s.top = first.add(frame);
        first
    }
}

#[cold]
#[inline(never)]
unsafe fn retire(s: &mut Stack) {
    unsafe {
        let chunk = s.newest;
        let older = (*chunk).older;
        if older.is_null() { return; }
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

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub unsafe extern "C" fn idris_rt_frame_push(bytes: i64) -> *mut u8 {
    // Both closed stacks are shared. Only a positive request can test room without finding its owner.
    if bytes == 0 { return unsafe { idris_rt_frame_top() }; }
    let frame = bytes as usize;
    #[cfg(not(target_arch = "wasm64"))]
    let stack = unsafe { &raw mut (*crate::platform::local::cache()).frames };
    #[cfg(target_arch = "wasm64")]
    let stack = unsafe { active() };
    unsafe { try_push(stack, frame).unwrap_or_else(|| push_slow(frame)) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub unsafe extern "C" fn idris_rt_frame_top() -> *mut u8 {
    unsafe { (*active()).top }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub unsafe extern "C" fn idris_rt_frame_pop(bytes: i64) {
    unsafe {
        let s = &mut *active();
        s.top = s.top.wrapping_sub(bytes as usize);
        if s.top == s.newest.wrapping_add(1).cast() { retire(s); }
    }
}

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
