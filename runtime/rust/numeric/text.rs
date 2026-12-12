// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native integer spelling uses GMP for cell-backed magnitudes.

use super::{gmp::*, memory, reach};
use crate::{
    io,
    strings::{Decimal, Str},
    word::*,
};
use core::ffi::CStr;

pub(crate) fn from_digits(neg: bool, base: u8, digits: &[u8]) -> i64 {
    // GMP needs up to two extra limbs and NUL-terminated ungrouped
    // text. Write the sign into that same buffer to avoid a negation.
    let bits = match base {
        2 => 1,
        8 => 3,
        _ => 4,
    };
    reach(digits.len() / 64 * bits + bits + 2);
    unsafe {
        let bytes = memory::allocate(digits.len() + 2);
        bytes.write(b'-');
        let mut n = neg as usize;
        for &b in digits {
            if b != b'_' {
                bytes.add(n).write(b);
                n += 1;
            }
        }
        bytes.add(n).write(0);
        let value = result(|z| {
            __gmpz_set_str(z, bytes, base as i32);
        });
        memory::release(bytes);
        value
    }
}

unsafe fn format_big(z: &Z, dst: *mut u8) -> usize {
    unsafe {
        __gmpz_get_str(dst, 10, z);
        CStr::from_ptr(dst.cast()).to_bytes().len()
    }
}

// GMP may write one extra digit of bound, a sign and a NUL. Only a
// buffered output stream can provide this spare room directly.
unsafe fn big_digits(
    v: i64,
    output: bool,
    consume: impl FnOnce(*const u8, usize) -> usize,
) -> usize {
    let mut scratch = 0;
    unsafe {
        let z = view(Operand::read(v, &mut scratch));
        let room = __gmpz_sizeinbase(&z, 10) + 2;
        if output && room <= io::BUFFER_SIZE {
            let n = format_big(&z, io::output_room(room));
            io::output_written(n);
            return n;
        }
        let p = memory::allocate(room);
        let n = format_big(&z, p);
        let taken = consume(p, n);
        memory::release(p);
        taken
    }
}

unsafe fn put(s: *mut Str, at: usize, bytes: *const u8, n: usize) -> usize {
    unsafe {
        assert!(at <= (*s).bytes && n <= (*s).bytes - at);
        Str::data(s)
            .cast_mut()
            .add(at)
            .copy_from_nonoverlapping(bytes, n);
    }
    at + n
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_text_bytes_big(v: i64) -> usize {
    if v & 1 != 0 {
        return Decimal::signed(v >> 1).len;
    }
    unsafe { big_digits(v, false, |_, n| n) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_big(s: *mut Str, at: usize, v: i64) -> usize {
    if v & 1 != 0 {
        return unsafe { Decimal::signed(v >> 1).at(s, at) };
    }
    unsafe { big_digits(v, false, |p, n| put(s, at, p, n)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_big(v: i64) {
    if v & 1 != 0 {
        return unsafe { Decimal::signed(v >> 1).output() };
    }
    unsafe {
        big_digits(v, true, |p, n| {
            io::put_output(p, n);
            n
        });
    }
}
