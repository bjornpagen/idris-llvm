// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! String cells hold their UTF-8 bytes immediately after the two lengths.

use core::{mem, ptr, slice};

mod build;
#[cfg(not(target_arch = "wasm64"))]
pub(crate) use build::encode;
pub(crate) use build::{Decimal, alloc, decode_utf8};

#[repr(C)]
pub(crate) struct Str {
    count: u32,
    pub(crate) info: u32,
    pub(crate) bytes: usize,
    pub(crate) scalars: usize,
}

#[repr(C)]
struct StaticStr<const N: usize> { header: Str, bytes: [u8; N] }

impl<const N: usize> StaticStr<N> {
    const fn ascii(bytes: &[u8; N]) -> Self {
        Self { header: Str { count: 0, info: 0, bytes: N, scalars: N }, bytes: *bytes }
    }
}

const _: () = {
    assert!(mem::offset_of!(Str, bytes) == 8 && mem::offset_of!(Str, scalars) == 16 && mem::size_of::<Str>() == 24);
    assert!(mem::offset_of!(StaticStr<1>, bytes) == mem::size_of::<Str>());
};

#[cfg(target_os = "macos")]
static OS_NAME: StaticStr<6> = StaticStr::ascii(b"darwin");
#[cfg(target_os = "linux")]
static OS_NAME: StaticStr<5> = StaticStr::ascii(b"linux");
#[cfg(target_arch = "wasm64")]
static OS_NAME: StaticStr<6> = StaticStr::ascii(b"wasm64");
#[cfg(not(any(target_os = "macos", target_os = "linux", target_arch = "wasm64")))]
static OS_NAME: StaticStr<4> = StaticStr::ascii(b"unix");
static CODEGEN_NAME: StaticStr<10> = StaticStr::ascii(b"idris-llvm");

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_os() -> *const Str { (&raw const OS_NAME).cast() }

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_codegen() -> *const Str { (&raw const CODEGEN_NAME).cast() }

impl Str {
    pub(crate) fn data(s: *const Self) -> *const u8 { s.wrapping_add(1).cast() }
    pub(crate) unsafe fn as_bytes<'a>(s: *const Self) -> &'a [u8] { unsafe { slice::from_raw_parts(Self::data(s), (*s).bytes) } }
    fn ascii(&self) -> bool { self.bytes == self.scalars }

    unsafe fn boundary(s: *const Self, offset: i64) -> usize {
        let bytes = unsafe { Self::as_bytes(s) };
        let mut at = (offset.max(0) as usize).min(bytes.len());
        while let Some(&b) = bytes.get(at) && b & 0xc0 == 0x80 { at -= 1; }
        at
    }

    unsafe fn advance(s: *const Self, at: usize, count: usize) -> usize {
        if unsafe { (*s).ascii() } { at + count } else { unsafe { advance_utf8(Self::data(s), at, count) } }
    }

    unsafe fn substr(s: *const Self, first: usize, count: usize) -> *const Self {
        if count == 0 { return unsafe { alloc(0, 0) }; }
        let begin = unsafe { Self::advance(s, 0, first) };
        let end = if first + count == unsafe { (*s).scalars } { unsafe { (*s).bytes } }
            else { unsafe { Self::advance(s, begin, count) } };
        unsafe { build::copy(Self::data(s).add(begin), end - begin, count) }
    }
}

fn width(lead: u8) -> usize {
    1 + (lead >= 0xc0) as usize + (lead >= 0xe0) as usize + (lead >= 0xf0) as usize
}

#[inline(never)]
unsafe fn decode(p: *const u8) -> i32 {
    unsafe {
        let bits = |i, mask: u8| (*p.add(i) & mask) as i32;
        match width(*p) {
            1 => bits(0, 127),
            2 => bits(0, 31) << 6 | bits(1, 63),
            3 => bits(0, 15) << 12 | bits(1, 63) << 6 | bits(2, 63),
            _ => bits(0, 7) << 18 | bits(1, 63) << 12 | bits(2, 63) << 6 | bits(3, 63),
        }
    }
}

unsafe fn advance_utf8(p: *const u8, mut at: usize, count: usize) -> usize {
    for _ in 0..count { at += width(unsafe { *p.add(at) }); }
    at
}

#[inline(never)]
unsafe fn str_cmp_slow(a: *const Str, b: *const Str) -> i32 {
    unsafe { Str::as_bytes(a).cmp(Str::as_bytes(b)) as i32 }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_cmp(a: *const Str, b: *const Str) -> i32 {
    if a == b { 0 } else { unsafe { str_cmp_slow(a, b) } }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_is_prefix(prefix: *const Str, s: *const Str) -> bool {
    unsafe { Str::as_bytes(s).starts_with(Str::as_bytes(prefix)) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_is_suffix(suffix: *const Str, s: *const Str) -> bool {
    unsafe { Str::as_bytes(s).ends_with(Str::as_bytes(suffix)) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_length(s: *const Str) -> i64 { unsafe { (*s).scalars as i64 } }

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_bytes_length(s: *const Str) -> i64 { unsafe { (*s).bytes as i64 } }

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_head(s: *const Str) -> i32 {
    let p = Str::data(s);
    let lead = unsafe { *p };
    if lead < 0x80 { lead as i32 } else { unsafe { decode(p) } }
}

#[inline(never)]
unsafe fn index_utf8(p: *const u8, i: usize) -> i32 { unsafe { decode(p.add(advance_utf8(p, 0, i))) } }

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_index(s: *const Str, index: i64) -> i32 {
    let p = Str::data(s);
    if unsafe { (*s).ascii() } { unsafe { *p.add(index as usize) as i32 } }
    else { unsafe { index_utf8(p, index as usize) } }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_char_at(s: *const Str, index: i64) -> i32 {
    if (index as usize) < unsafe { (*s).scalars } { unsafe { idris_rt_str_index(s, index) } } else { 0 }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_tail(s: *const Str) -> *const Str {
    unsafe { Str::substr(s, 1, (*s).scalars - 1) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_substr(s: *const Str, start: i64, len: i64) -> *const Str {
    let scalars = unsafe { (*s).scalars };
    let first = (start.max(0) as usize).min(scalars);
    unsafe { Str::substr(s, first, (len.max(0) as usize).min(scalars - first)) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_reverse(s: *const Str) -> *const Str {
    let (n, scalars, src) = unsafe { ((*s).bytes, (*s).scalars, Str::data(s)) };
    let out = unsafe { alloc(n, scalars) };
    let dst = Str::data(out).cast_mut();
    if n == scalars {
        for i in 0..n { unsafe { dst.add(i).write(*src.add(n - 1 - i)) }; }
    } else {
        let mut at = 0;
        while at < n {
            let step = width(unsafe { *src.add(at) });
            unsafe { ptr::copy_nonoverlapping(src.add(at), dst.add(n - at - step), step); }
            at += step;
        }
    }
    out
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) unsafe extern "C" fn idris_rt_str_scalar_at(s: *const Str, offset: i64) -> i32 {
    match unsafe { Str::as_bytes(s) }.get(offset.max(0) as usize) {
        None => 0,
        Some(&b) if b < 0x80 => b as i32,
        Some(_) => unsafe { decode(Str::data(s).add(Str::boundary(s, offset))) },
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline]
pub(crate) extern "C" fn idris_rt_str_scalar_bytes(c: i32) -> i64 {
    let u = c as u32;
    if u < 0x80 { 1 } else { 2 + (u >= 0x800) as i64 + (u >= 0x10000) as i64 }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_str_drop_bytes(s: *const Str, offset: i64) -> *const Str {
    let at = unsafe { Str::boundary(s, offset) };
    let (bytes, scalars, src) = unsafe { ((*s).bytes, (*s).scalars, Str::data(s)) };
    let n = bytes - at;
    let out_scalars = if n == 0 || bytes == scalars { n } else { scalars - unsafe { build::idris_rt_utf8_count(src, at) } };
    unsafe { build::copy(src.add(at), n, out_scalars) }
}
