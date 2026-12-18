// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native large arithmetic writes GMP limbs directly into a fresh cell.
//! Only operations requiring the mpz layer use a separate GMP result.

mod arithmetic;
mod gmp;
mod text;

use crate::{memory, word::*};
pub(crate) use arithmetic::{mul, quotient, remainder, sum};
use gmp::*;
pub(crate) use text::from_digits;

pub(crate) fn from_double(x: f64) -> i64 {
    result(|z| unsafe { __gmpz_set_d(z, x) })
}

pub(crate) unsafe fn shift_left(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    unsafe { __gmpn_lshift(p, d.as_ptr(), d.len(), bits) }
}

pub(crate) unsafe fn shift_right(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    unsafe { __gmpn_rshift(p, d.as_ptr(), d.len(), bits) }
}

pub(crate) unsafe fn increment(p: *mut u64, n: usize) -> u64 {
    unsafe { __gmpn_add_1(p, p, n, 1) }
}

// GMP's mpz layer supplies infinite two's-complement semantics when
// either argument is negative. Nonnegative operations write directly to
// the result cell, copying any untouched upper limbs.
#[inline(never)]
#[cold]
pub(crate) unsafe fn combine(a: i64, b: i64, op: Logic) -> i64 {
    let (mut l, mut r) = (0, 0);
    let mut x = unsafe { Operand::read(a, &mut l) };
    let mut y = unsafe { Operand::read(b, &mut r) };
    if x.d.len() < y.d.len() {
        core::mem::swap(&mut x, &mut y);
    }
    if x.neg || y.neg {
        reach(x.d.len() + 1);
        let apply = match op {
            Logic::And => __gmpz_and,
            Logic::Or => __gmpz_ior,
            Logic::Xor => __gmpz_xor,
        };
        return result(|z| unsafe { apply(z, &view(x), &view(y)) });
    }
    let (u, v) = (x.d, y.d);
    let m = v.len();
    let n = if matches!(op, Logic::And) { m } else { u.len() };
    if n == 0 {
        return ZERO;
    }
    if n == 1 {
        let lo = v.first().copied().unwrap_or(0);
        return single(
            false,
            match op {
                Logic::And => u[0] & lo,
                Logic::Or => u[0] | lo,
                Logic::Xor => u[0] ^ lo,
            },
        );
    }
    let made = Made::new(n);
    let p = made.digits();
    unsafe {
        if m != 0 {
            let apply = match op {
                Logic::And => __gmpn_and_n,
                Logic::Or => __gmpn_ior_n,
                Logic::Xor => __gmpn_xor_n,
            };
            apply(p, u.as_ptr(), v.as_ptr(), m);
        }
        if n > m {
            p.add(m).copy_from_nonoverlapping(u.as_ptr().add(m), n - m);
        }
        made.finish(false, trim(p, n))
    }
}
