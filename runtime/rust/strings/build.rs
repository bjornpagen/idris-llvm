// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::Str;
#[cfg(not(target_arch = "wasm64"))]
use crate::end;
use crate::memory;
#[cfg(not(target_arch = "wasm64"))]
use core::mem;
use core::{ptr, slice};

#[cfg(not(target_arch = "wasm64"))]
unsafe extern "C" {
    fn idris_simd_count(p: *const u8, n: usize) -> usize;
    fn idris_simd_validate_count(p: *const u8, n: usize) -> usize;
}

static EMPTY: Str = Str { count: 0, info: 0, bytes: 0, scalars: 0 };

pub(crate) unsafe fn alloc(bytes: usize, scalars: usize) -> *mut Str {
    if bytes == 0 { return (&raw const EMPTY).cast_mut(); }
    #[cfg(target_arch = "wasm64")]
    { crate::wasm::text(bytes, scalars) }
    #[cfg(not(target_arch = "wasm64"))]
    unsafe {
        let size = bytes.checked_add(mem::size_of::<Str>()).unwrap_or_else(|| end::oom());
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
    if n == 0 { return 0; }
    #[cfg(target_arch = "wasm64")]
    { crate::wasm::count_utf8(unsafe { slice::from_raw_parts(p, n) }).unwrap() }
    #[cfg(not(target_arch = "wasm64"))]
    unsafe { idris_simd_count(p, n) }
}

pub(super) unsafe fn copy(p: *const u8, n: usize, scalars: usize) -> *const Str {
    unsafe {
        let s = alloc(n, scalars);
        if n != 0 { ptr::copy_nonoverlapping(p, Str::data(s).cast_mut(), n); }
        s
    }
}

#[unsafe(export_name = "idris_rt_str_from_utf8")]
pub(crate) unsafe extern "C" fn from_utf8(p: *const u8, n: usize) -> *const Str {
    unsafe { copy(p, n, idris_rt_utf8_count(p, n)) }
}

#[unsafe(export_name = "idris_rt_str_from_bytes")]
pub(crate) unsafe extern "C" fn decode_utf8(p: *const u8, n: usize) -> *const Str {
    if n == 0 { return &EMPTY; }
    let input = unsafe { slice::from_raw_parts(p, n) };
    #[cfg(target_arch = "wasm64")]
    let count = crate::wasm::count_utf8(input).unwrap_or(usize::MAX);
    #[cfg(not(target_arch = "wasm64"))]
    let count = unsafe { idris_simd_validate_count(p, n) };
    if count != usize::MAX { return unsafe { copy(p, n, count) }; }
    let (mut bytes, mut scalars) = (0usize, 0);
    for part in input.utf8_chunks() {
        let replacement = !part.invalid().is_empty() as usize;
        bytes = bytes.checked_add(part.valid().len() + 3 * replacement).unwrap_or_else(|| {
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
                ptr::copy_nonoverlapping(b"\xEF\xBF\xBD".as_ptr(), out, 3);
                out = out.add(3);
            }
        }
        s
    }
}

#[inline(always)]
pub(crate) unsafe fn encode(c: i32, out: *mut u8) -> usize {
    let u = c as u32;
    if u < 0x80 { unsafe { out.write(u as u8) }; return 1; }
    unsafe { encode_non_ascii(u, out) }
}

#[cold]
#[inline(never)]
unsafe fn encode_non_ascii(u: u32, out: *mut u8) -> usize {
    let n = super::idris_rt_str_scalar_bytes(u as i32) as usize;
    unsafe {
        out.write((0xf00 >> n) as u8 | (u >> (6 * (n - 1))) as u8);
        for i in 1..n { out.add(i).write(0x80 | ((u >> (6 * (n - 1 - i))) & 63) as u8); }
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
        if n != 0 {
            assert!(at <= (*s).bytes && n <= (*s).bytes - at);
            ptr::copy_nonoverlapping(Str::data(part), Str::data(s).cast_mut().add(at), n);
        }
        at + n
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_grow(old: *mut Str, bytes: usize) -> *mut Str {
    unsafe {
        let room = if old.is_null() { 0 } else { (*old).bytes };
        let new = alloc(bytes.max(2 * room), 0);
        #[cfg(not(target_arch = "wasm64"))]
        { (*new).bytes = room_for((*new).bytes); }
        if room != 0 {
            ptr::copy_nonoverlapping(Str::data(old), Str::data(new).cast_mut(), room);
            memory::free_cell(old.cast());
        }
        new
    }
}

#[cfg(not(target_arch = "wasm64"))]
fn room_for(bytes: usize) -> usize {
    memory::class_size(bytes + mem::size_of::<Str>()) - mem::size_of::<Str>()
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_freeze(s: *mut Str, bytes: usize, scalars: usize) -> *const Str {
    if s.is_null() { return &EMPTY; }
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

pub(crate) struct Decimal { negative: bool, value: u64, pub(crate) len: usize }

impl Decimal {
    pub(crate) fn unsigned(value: u64) -> Self {
        Self { value, len: value.checked_ilog10().unwrap_or(0) as usize + 1, negative: false }
    }
    pub(crate) fn signed(value: i64) -> Self {
        let mut d = Self::unsigned(value.unsigned_abs());
        d.negative = value < 0;
        d.len += d.negative as usize;
        d
    }
    pub(crate) unsafe fn write(self, dst: *mut u8) {
        let mut v = self.value;
        unsafe {
            let mut p = dst.add(self.len);
            loop {
                p = p.sub(1);
                p.write(b'0' + (v % 10) as u8);
                v /= 10;
                if v == 0 { break; }
            }
            if self.negative { dst.write(b'-'); }
        }
    }
    pub(crate) unsafe fn at(self, s: *mut Str, offset: usize) -> usize {
        let n = self.len;
        unsafe {
            assert!(offset <= (*s).bytes && n <= (*s).bytes - offset);
            self.write(Str::data(s).cast_mut().add(offset));
        }
        offset + n
    }
    #[cfg(not(target_arch = "wasm64"))]
    pub(crate) unsafe fn output(self) {
        let n = self.len;
        unsafe { self.write(crate::io::output_room(n)); crate::io::output_written(n); }
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_text_bytes_s(x: i64) -> usize { Decimal::signed(x).len }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_text_bytes_u(x: u64) -> usize { Decimal::unsigned(x).len }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_s(s: *mut Str, at: usize, x: i64) -> usize {
    unsafe { Decimal::signed(x).at(s, at) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_u(s: *mut Str, at: usize, x: u64) -> usize {
    unsafe { Decimal::unsigned(x).at(s, at) }
}
#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_s(value: i64) { unsafe { Decimal::signed(value).output() } }
#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_u(value: u64) { unsafe { Decimal::unsigned(value).output() } }
