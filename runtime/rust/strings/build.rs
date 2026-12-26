// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::Str;
#[cfg(not(target_arch = "wasm64"))]
use core::mem;
use core::{ptr, slice};

#[cfg(not(target_arch = "wasm64"))]
use crate::end;
use crate::memory;
#[cfg(not(target_arch = "wasm64"))]
unsafe extern "C" {
    fn idris_simd_count(p: *const u8, n: usize) -> usize;
    fn idris_simd_validate_count(p: *const u8, n: usize) -> usize;
}

// A builder owns all its bytes until freeze. The empty string is immortal,
// and no builder with a nonempty write can ever point at it.
static EMPTY: Str = Str {
    count: 0,
    info: 0,
    bytes: 0,
    scalars: 0,
};

pub(crate) unsafe fn alloc(bytes: usize, scalars: usize) -> *mut Str {
    if bytes == 0 {
        return (&raw const EMPTY).cast_mut();
    }
    #[cfg(target_arch = "wasm64")]
    {
        crate::wasm::text(bytes, scalars)
    }
    #[cfg(not(target_arch = "wasm64"))]
    unsafe {
        let size = bytes
            .checked_add(mem::size_of::<Str>())
            .unwrap_or_else(|| end::oom());
        let s = memory::new_cell(size).cast::<Str>();
        (*s).info = if size <= 128 { size as u32 } else { 0 };
        (*s).bytes = bytes;
        (*s).scalars = scalars;
        s
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_alloc(bytes: i64, scalars: i64) -> *mut Str {
    unsafe { alloc(bytes as usize, scalars as usize) }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn idris_rt_utf8_count(p: *const u8, n: usize) -> usize {
    if n == 0 {
        return 0;
    }
    #[cfg(target_arch = "wasm64")]
    {
        crate::wasm::count_utf8(unsafe { slice::from_raw_parts(p, n) }).unwrap()
    }
    #[cfg(not(target_arch = "wasm64"))]
    unsafe {
        idris_simd_count(p, n)
    }
}

pub(super) unsafe fn copy(p: *const u8, n: usize, scalars: usize) -> *const Str {
    unsafe {
        let s = alloc(n, scalars);
        if n != 0 {
            ptr::copy_nonoverlapping(p, Str::data(s).cast_mut(), n);
        }
        s
    }
}

#[unsafe(export_name = "idris_rt_str_from_utf8")]
pub(crate) unsafe extern "C" fn from_utf8(p: *const u8, n: usize) -> *const Str {
    unsafe { copy(p, n, idris_rt_utf8_count(p, n)) }
}

// Valid text needs one SIMD pass. For a malformed input, Utf8Chunks takes
// exactly one maximal invalid subpart at a time, including a truncated tail.
#[unsafe(export_name = "idris_rt_str_from_bytes")]
pub(crate) unsafe extern "C" fn decode_utf8(p: *const u8, n: usize) -> *const Str {
    if n == 0 {
        return &EMPTY;
    }
    let input = unsafe { slice::from_raw_parts(p, n) };
    #[cfg(target_arch = "wasm64")]
    let count = crate::wasm::count_utf8(input).unwrap_or(usize::MAX);
    #[cfg(not(target_arch = "wasm64"))]
    let count = unsafe { idris_simd_validate_count(p, n) };
    if count != usize::MAX {
        return unsafe { copy(p, n, count) };
    }
    let mut bytes = 0usize;
    let mut scalars = 0;
    for part in input.utf8_chunks() {
        let replacement = !part.invalid().is_empty() as usize;
        bytes = bytes
            .checked_add(part.valid().len() + 3 * replacement)
            .unwrap_or_else(|| {
                #[cfg(target_arch = "wasm64")]
                core::arch::wasm64::unreachable();
                #[cfg(not(target_arch = "wasm64"))]
                end::oom()
            });
        scalars += part.valid().chars().count() + replacement;
    }
    unsafe {
        let s = alloc(bytes, scalars);
        let mut out = Str::data(s).cast_mut();
        for part in input.utf8_chunks() {
            let valid = part.valid();
            ptr::copy_nonoverlapping(valid.as_ptr(), out, valid.len());
            out = out.add(valid.len());
            if !part.invalid().is_empty() {
                ptr::copy_nonoverlapping("�".as_ptr(), out, 3);
                out = out.add(3);
            }
        }
        s
    }
}

// The compiler's scalar-width operation is defined even for a raw 32-bit
// character outside the Unicode range. Match that width for every word.
#[inline(always)]
pub(crate) unsafe fn encode(c: i32, out: *mut u8) -> usize {
    let u = c as u32;
    if u < 0x80 {
        unsafe { out.write(u as u8) };
        return 1;
    }
    unsafe { encode_non_ascii(u, out) }
}

#[cold]
#[inline(never)]
unsafe fn encode_non_ascii(u: u32, out: *mut u8) -> usize {
    let n = super::idris_rt_str_scalar_bytes(u as i32) as usize;
    unsafe {
        out.write((0xf00 >> n) as u8 | (u >> (6 * (n - 1))) as u8);
        for i in 1..n {
            out.add(i)
                .write(0x80 | ((u >> (6 * (n - 1 - i))) & 63) as u8);
        }
    }
    n
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
unsafe extern "C" fn idris_rt_str_put_char(s: *mut Str, at: usize, c: i32) -> usize {
    unsafe {
        let n = super::idris_rt_str_scalar_bytes(c) as usize;
        assert!(at <= (*s).bytes && n <= (*s).bytes - at);
        at + encode(c, Str::data(s).cast_mut().add(at))
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_str(s: *mut Str, at: usize, part: *const Str) -> usize {
    unsafe {
        let n = (*part).bytes;
        // A growable builder has no cell until its first nonempty write.
        if n != 0 {
            assert!(at <= (*s).bytes && n <= (*s).bytes - at);
            ptr::copy_nonoverlapping(Str::data(part), Str::data(s).cast_mut().add(at), n);
        }
        at + n
    }
}

// Twice the room each time, so a text is copied in proportion to its length.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_grow(old: *mut Str, bytes: usize) -> *mut Str {
    unsafe {
        let room = if old.is_null() { 0 } else { (*old).bytes };
        let new = alloc(bytes.max(2 * room), 0);
        #[cfg(not(target_arch = "wasm64"))]
        {
            (*new).bytes = room_for((*new).bytes);
        }
        if room != 0 {
            ptr::copy_nonoverlapping(Str::data(old), Str::data(new).cast_mut(), room);
            memory::free_cell(old.cast());
        }
        new
    }
}

// All the bytes of the cell that the allocator gives for a text of `bytes`.
#[cfg(not(target_arch = "wasm64"))]
fn room_for(bytes: usize) -> usize {
    memory::class_size(bytes + mem::size_of::<Str>()) - mem::size_of::<Str>()
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_freeze(s: *mut Str, bytes: usize, scalars: usize) -> *const Str {
    if s.is_null() {
        return &EMPTY;
    }
    unsafe {
        assert!(bytes <= (*s).bytes && scalars <= bytes);
        #[cfg(not(target_arch = "wasm64"))]
        if room_for(bytes) != (*s).bytes {
            let text = copy(Str::data(s), bytes, scalars);
            memory::free_cell(s.cast());
            return text;
        }
        (*s).bytes = bytes;
        (*s).scalars = scalars;
    }
    s
}
