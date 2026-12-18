// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! String cells hold their UTF-8 bytes immediately after the two lengths.
//! Inputs are borrowed for one call. Results own a fresh cell or the
//! persistent empty string, including when a slice covers the whole input.

use core::{mem, ptr, slice};

mod build;
mod decimal;
#[cfg(not(target_arch = "wasm64"))]
pub(crate) use build::encode;
pub(crate) use build::{alloc, decode_utf8};
pub(crate) use decimal::Decimal;

#[repr(C)]
pub(crate) struct Str {
    count: u32,
    pub(crate) info: u32,
    pub(crate) bytes: usize,
    pub(crate) scalars: usize,
}

const _: () = {
    assert!(mem::offset_of!(Str, bytes) == 8);
    assert!(mem::offset_of!(Str, scalars) == 16);
    assert!(mem::size_of::<Str>() == 24);
};

impl Str {
    pub(crate) fn data(s: *const Self) -> *const u8 {
        s.wrapping_add(1).cast()
    }

    // The payload lies in the original cell allocation beyond its header.
    // Only immutable bytes are borrowed, never the mutable reference count.
    unsafe fn read<'a>(s: *const Self) -> Text<'a> {
        unsafe {
            Text {
                bytes: slice::from_raw_parts(Self::data(s), (*s).bytes),
                scalars: (*s).scalars,
            }
        }
    }
}

struct Text<'a> {
    bytes: &'a [u8],
    scalars: usize,
}

fn width(lead: u8) -> usize {
    1 + (lead >= 0xc0) as usize + (lead >= 0xe0) as usize + (lead >= 0xf0) as usize
}

// Every caller starts at the first byte of a complete scalar.
#[inline(never)]
unsafe fn decode(p: *const u8) -> i32 {
    unsafe {
        let lead = *p as i32;
        if lead < 0x80 {
            return lead;
        }
        let b = (*p.add(1) & 63) as i32;
        if lead < 0xe0 {
            return (lead & 31) << 6 | b;
        }
        let c = (*p.add(2) & 63) as i32;
        if lead < 0xf0 {
            return (lead & 15) << 12 | b << 6 | c;
        }
        let d = (*p.add(3) & 63) as i32;
        (lead & 7) << 18 | b << 12 | c << 6 | d
    }
}

// Non-ASCII offsets advance by whole scalar widths, starting on a lead byte.
unsafe fn advance_utf8(p: *const u8, mut at: usize, count: usize) -> usize {
    for _ in 0..count {
        at += width(unsafe { *p.add(at) });
    }
    at
}

impl Text<'_> {
    fn ascii(&self) -> bool {
        self.bytes.len() == self.scalars
    }

    // Clamp first, then round an interior continuation byte back to its lead.
    fn boundary(&self, offset: i64) -> usize {
        let mut at = (offset.max(0) as usize).min(self.bytes.len());
        while let Some(b) = self.bytes.get(at) {
            if b & 0xc0 != 0x80 {
                break;
            }
            at -= 1;
        }
        at
    }

    // Both ends are scalar boundaries in this string.
    unsafe fn advance(&self, at: usize, count: usize) -> usize {
        if self.ascii() {
            return at + count;
        }
        unsafe { advance_utf8(self.bytes.as_ptr(), at, count) }
    }

    unsafe fn copy(&self, begin: usize, end: usize, scalars: usize) -> *const Str {
        let n = end - begin;
        unsafe {
            let out = alloc(n, scalars);
            if n != 0 {
                ptr::copy_nonoverlapping(
                    self.bytes.as_ptr().add(begin),
                    Str::data(out).cast_mut(),
                    n,
                );
            }
            out
        }
    }

    unsafe fn substr(&self, first: usize, count: usize) -> *const Str {
        if count == 0 {
            return unsafe { alloc(0, 0) };
        }
        let begin = unsafe { self.advance(0, first) };
        let end = if first + count == self.scalars {
            self.bytes.len()
        } else {
            unsafe { self.advance(begin, count) }
        };
        unsafe { self.copy(begin, end, count) }
    }
}

// Lexicographic unsigned-byte order is the scalar order of UTF-8.
// Slice comparison normalizes the result and accounts for unequal lengths.
#[cold]
#[inline(never)]
unsafe fn str_cmp_slow(a: *const Str, b: *const Str) -> i32 {
    let (a, b) = unsafe { (Str::read(a).bytes, Str::read(b).bytes) };
    match (a.split_first(), b.split_first()) {
        (Some((x, xs)), Some((y, ys))) => x.cmp(y).then_with(|| xs.cmp(ys)) as i32,
        _ => a.len().cmp(&b.len()) as i32,
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_cmp(a: *const Str, b: *const Str) -> i32 {
    if a == b {
        return 0;
    }
    unsafe { str_cmp_slow(a, b) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_length(s: *const Str) -> i64 {
    unsafe { (*s).scalars as i64 }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_bytes_length(s: *const Str) -> i64 {
    unsafe { (*s).bytes as i64 }
}

// Lowering checks both that the string is non-empty and that each index
// lies in its scalar range. Keep the direct ASCII paths small for inlining.
#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_head(s: *const Str) -> i32 {
    let p = Str::data(s);
    let lead = unsafe { *p };
    if lead < 0x80 {
        lead as i32
    } else {
        unsafe { decode(p) }
    }
}

#[inline(never)]
unsafe fn index_utf8(p: *const u8, i: usize) -> i32 {
    unsafe { decode(p.add(advance_utf8(p, 0, i))) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_index(s: *const Str, index: i64) -> i32 {
    let text = unsafe { Str::read(s) };
    if text.ascii() {
        unsafe { *text.bytes.get_unchecked(index as usize) as i32 }
    } else {
        unsafe { index_utf8(text.bytes.as_ptr(), index as usize) }
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_tail(s: *const Str) -> *const Str {
    let text = unsafe { Str::read(s) };
    unsafe { text.substr(1, text.scalars - 1) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_substr(
    s: *const Str,
    start: i64,
    len: i64,
) -> *const Str {
    let text = unsafe { Str::read(s) };
    let first = (start.max(0) as usize).min(text.scalars);
    unsafe { text.substr(first, (len.max(0) as usize).min(text.scalars - first)) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_reverse(s: *const Str) -> *const Str {
    let text = unsafe { Str::read(s) };
    let n = text.bytes.len();
    let out = unsafe { alloc(n, text.scalars) };
    let dst = Str::data(out).cast_mut();
    if text.ascii() {
        for i in 0..n {
            unsafe { dst.add(i).write(*text.bytes.get_unchecked(n - 1 - i)) };
        }
    } else {
        let mut at = 0;
        while at < n {
            let step = width(unsafe { *text.bytes.get_unchecked(at) });
            unsafe {
                ptr::copy_nonoverlapping(text.bytes.as_ptr().add(at), dst.add(n - at - step), step);
            }
            at += step;
        }
    }
    out
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_scalar_at(s: *const Str, offset: i64) -> i32 {
    let text = unsafe { Str::read(s) };
    match text.bytes.get(offset.max(0) as usize) {
        None => 0,
        Some(&b) if b < 0x80 => b as i32,
        Some(_) => unsafe { decode(text.bytes.as_ptr().add(text.boundary(offset))) },
    }
}

// Even a value outside the scalar range has the width the encoder writes.
#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) extern "C" fn idris_rt_str_scalar_bytes(c: i32) -> i64 {
    let u = c as u32;
    if u < 0x80 {
        return 1;
    }
    2 + (u >= 0x800) as i64 + (u >= 0x10000) as i64
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_drop_bytes(s: *const Str, offset: i64) -> *const Str {
    let text = unsafe { Str::read(s) };
    let at = text.boundary(offset);
    let n = text.bytes.len() - at;
    let scalars = if n == 0 || text.ascii() {
        n
    } else {
        text.scalars - unsafe { build::idris_rt_utf8_count(text.bytes.as_ptr(), at) }
    };
    unsafe { text.copy(at, text.bytes.len(), scalars) }
}
