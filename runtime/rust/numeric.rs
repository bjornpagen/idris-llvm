// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native large arithmetic writes GMP limbs directly into a fresh cell.

mod arithmetic;
mod gmp;

use crate::{io, memory, strings::{Decimal, Str}, word::*};
pub(crate) use arithmetic::{mul, quotient, remainder, sum};
use core::ffi::CStr;
use gmp::*;

pub(crate) fn from_double(x: f64) -> i64 { result(|z| unsafe { __gmpz_set_d(z, x) }) }

pub(crate) unsafe fn shift_left(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    unsafe { __gmpn_lshift(p, d.as_ptr(), d.len(), bits) }
}

pub(crate) unsafe fn shift_right(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    unsafe { __gmpn_rshift(p, d.as_ptr(), d.len(), bits) }
}

pub(crate) unsafe fn increment(p: *mut u64, n: usize) -> u64 {
    unsafe { __gmpn_add_1(p, p, n, 1) }
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn combine(a: i64, b: i64, op: Logic) -> i64 {
    let (mut l, mut r) = (0, 0);
    let mut x = unsafe { Operand::read(a, &mut l) };
    let mut y = unsafe { Operand::read(b, &mut r) };
    if x.d.len() < y.d.len() { core::mem::swap(&mut x, &mut y); }
    if x.neg || y.neg {
        reach(x.d.len() + 1);
        let apply = match op { Logic::And => __gmpz_and, Logic::Or => __gmpz_ior, Logic::Xor => __gmpz_xor };
        return result(|z| unsafe { apply(z, &view(x), &view(y)) });
    }
    let (u, v) = (x.d, y.d);
    let (m, n) = (v.len(), if matches!(op, Logic::And) { v.len() } else { u.len() });
    if n == 0 { return ZERO; }
    if n == 1 {
        let lo = v.first().copied().unwrap_or(0);
        return single(false, match op { Logic::And => u[0] & lo, Logic::Or => u[0] | lo, Logic::Xor => u[0] ^ lo });
    }
    let made = Made::new(n);
    let p = made.digits();
    unsafe {
        if m != 0 {
            let apply = match op { Logic::And => __gmpn_and_n, Logic::Or => __gmpn_ior_n, Logic::Xor => __gmpn_xor_n };
            apply(p, u.as_ptr(), v.as_ptr(), m);
        }
        if n > m { p.add(m).copy_from_nonoverlapping(u.as_ptr().add(m), n - m); }
        made.finish(false, trim(p, n))
    }
}

pub(crate) fn from_digits(neg: bool, base: u8, digits: &[u8]) -> i64 {
    let bits = match base { 2 => 1, 8 => 3, _ => 4 };
    reach(digits.len() / 64 * bits + bits + 2);
    unsafe {
        let bytes = memory::allocate(digits.len() + 2);
        bytes.write(b'-');
        let mut n = neg as usize;
        for &b in digits {
            if b != b'_' { bytes.add(n).write(b); n += 1; }
        }
        bytes.add(n).write(0);
        let value = result(|z| { __gmpz_set_str(z, bytes, base as i32); });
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

unsafe fn big_digits(v: i64, output: bool, consume: impl FnOnce(*const u8, usize) -> usize) -> usize {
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

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_text_bytes_big(v: i64) -> usize {
    if v & 1 != 0 { Decimal::signed(v >> 1).len } else { unsafe { big_digits(v, false, |_, n| n) } }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_big(s: *mut Str, at: usize, v: i64) -> usize {
    if v & 1 != 0 { return unsafe { Decimal::signed(v >> 1).at(s, at) }; }
    unsafe {
        big_digits(v, false, |p, n| {
            assert!(at <= (*s).bytes && n <= (*s).bytes - at);
            Str::data(s).cast_mut().add(at).copy_from_nonoverlapping(p, n);
            at + n
        })
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_big(v: i64) {
    if v & 1 != 0 { return unsafe { Decimal::signed(v >> 1).output() }; }
    unsafe { big_digits(v, true, |p, n| { io::put_output(p, n); n }); }
}
