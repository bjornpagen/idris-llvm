// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{fresh, gmp::*, memory, reach, trim};
use crate::word::*;
use core::{cmp::Ordering, mem::MaybeUninit};

fn wide(neg: bool, n: u128) -> i64 {
    let high = (n >> 64) as u64;
    if high == 0 {
        return single(neg, n as u64);
    }
    let made = Made::new(2);
    unsafe {
        made.digits().write(n as u64);
        made.digits().add(1).write(high);
        made.finish(neg, 2)
    }
}

// The destination may coincide with b. Both operands are nonempty,
// a >= b in magnitude and p has room for a.len() limbs.
unsafe fn difference(p: *mut u64, a: &[u64], b: *const u64, m: usize) -> usize {
    unsafe {
        if m == 1 {
            __gmpn_sub_1(p, a.as_ptr(), a.len(), *b);
        } else {
            __gmpn_sub(p, a.as_ptr(), a.len(), b, m);
        }
        trim(p, a.len())
    }
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn sum(a: i64, b: i64, subtract: bool) -> i64 {
    let (mut l, mut r) = (0, 0);
    let mut x = unsafe { Operand::read(a, &mut l) };
    let mut y = unsafe { Operand::read(b, &mut r) };
    y.neg ^= subtract;
    if x.d.len() < y.d.len() {
        core::mem::swap(&mut x, &mut y);
    }
    let (n, m) = (x.d.len(), y.d.len());
    if m == 0 {
        return fresh(x.neg, x.d);
    }
    reach(n + 1);
    if n == 1 {
        let (u, v) = (x.d[0], y.d[0]);
        return if x.neg == y.neg {
            wide(x.neg, u as u128 + v as u128)
        } else {
            single(x.neg ^ (u < v), u.abs_diff(v))
        };
    }
    if x.neg == y.neg {
        let made = Made::new(n + 1);
        let p = made.digits();
        unsafe {
            let carry = if m == 1 {
                __gmpn_add_1(p, x.d.as_ptr(), n, y.d[0])
            } else {
                __gmpn_add(p, x.d.as_ptr(), n, y.d.as_ptr(), m)
            };
            p.add(n).write(carry);
            return made.finish(x.neg, n + carry as usize);
        }
    }
    match x.cmp_abs(y) {
        Ordering::Equal => return ZERO,
        Ordering::Less => core::mem::swap(&mut x, &mut y),
        Ordering::Greater => {}
    }
    let made = Made::new(n);
    unsafe {
        let size = difference(made.digits(), x.d, y.d.as_ptr(), m);
        made.finish(x.neg, size)
    }
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn mul(a: i64, b: i64) -> i64 {
    if a == ZERO || b == ZERO {
        return ZERO;
    }
    let (mut l, mut r) = (0, 0);
    let mut x = unsafe { Operand::read(a, &mut l) };
    let mut y = unsafe { Operand::read(b, &mut r) };
    if x.d.len() < y.d.len() {
        core::mem::swap(&mut x, &mut y);
    }
    let (n, m) = (x.d.len(), y.d.len());
    let neg = x.neg != y.neg;
    if n == 1 {
        return wide(neg, x.d[0] as u128 * y.d[0] as u128);
    }
    let made = Made::new(n + m);
    let p = made.digits();
    unsafe {
        let high = if m == 1 {
            let carry = __gmpn_mul_1(p, x.d.as_ptr(), n, y.d[0]);
            p.add(n).write(carry);
            carry
        } else {
            __gmpn_mul(p, x.d.as_ptr(), n, y.d.as_ptr(), m)
        };
        made.finish(neg, n + m - usize::from(high == 0))
    }
}

// Only one of quotient and remainder escapes. Small discarded buffers
// stay on the stack, larger ones use the runtime's raw allocator.
fn scratch<T>(n: usize, use_buffer: impl FnOnce(*mut u64) -> T) -> T {
    if n <= 64 {
        let mut tmp = MaybeUninit::<[u64; 64]>::uninit();
        return use_buffer(tmp.as_mut_ptr().cast());
    }
    unsafe {
        let tmp = memory::allocate(n * 8);
        let result = use_buffer(tmp.cast());
        memory::release(tmp);
        result
    }
}

// For n == m or n == m+1, m >= 2, shift both magnitudes by the same
// number of bits to retain the top 63 bits of u. If both bounds on q
// agree then q*v < u < (q+1)*v. This proves a nonzero remainder and
// avoids reading the lower limbs, even for very large operands.
fn top_quotient(u: &[u64], v: &[u64]) -> Option<u64> {
    let n = u.len();
    let shift = 65 - u[n - 1].leading_zeros();
    let top = |high: u64, next: u64| ((((high as u128) << 64) | next as u128) >> shift) as u64;
    let a = top(u[n - 1], u[n - 2]);
    let b = top(v.get(n - 1).copied().unwrap_or(0), v[n - 2]);
    let q = a.checked_div(b)?;
    (q == a / (b + 1)).then_some(q)
}

// Given |a| = |b|*Q + R, adjust exactly when a < 0 and R != 0.
// Then |q| = Q + adjust and r = if adjust { |b|-R } else { R }.
// The caller supplies room for that possible extra carry limb.
unsafe fn divide(q: *mut u64, r: *mut u64, x: Operand<'_>, v: &[u64]) -> usize {
    let (n, m) = (x.d.len(), v.len());
    let mut size = n - m + 1;
    unsafe {
        __gmpn_tdiv_qr(q, r, 0, x.d.as_ptr(), n, v.as_ptr(), m);
        if x.neg && trim(r, m) != 0 && __gmpn_add_1(q, q, size, 1) != 0 {
            q.add(size).write(1);
            size += 1;
        }
        trim(q, size)
    }
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn quotient(a: i64, b: i64) -> i64 {
    let (mut l, mut r) = (0, 0);
    let x = unsafe { Operand::read(a, &mut l) };
    let y = unsafe { Operand::read(b, &mut r) };
    let (u, v) = (x.d, y.d);
    let (n, m) = (u.len(), v.len());
    let neg = x.neg != y.neg;
    let unit = if neg { -1 } else { ONE };
    let below_one = if x.neg { unit } else { ZERO };
    if n < m {
        return below_one;
    }
    reach(n - m + 2);
    if m == 1 {
        let divisor = v[0];
        if n == 1 {
            let q = u[0] / divisor + u64::from(x.neg && u[0] % divisor != 0);
            return single(neg, q);
        }
        let made = Made::new(n);
        let q = made.digits();
        unsafe {
            let rem = __gmpn_divrem_1(q, 0, u.as_ptr(), n, divisor);
            // If rem != 0 then divisor >= 2 and +1 cannot carry out.
            if x.neg && rem != 0 {
                __gmpn_add_1(q, q, n, 1);
            }
            return made.finish(neg, trim(q, n));
        }
    }
    if n == m && u[n - 1] < v[n - 1] {
        return below_one;
    }
    if n <= m + 1
        && let Some(q) = top_quotient(u, v)
    {
        return single(neg, q + x.neg as u64);
    }
    if n == m {
        match x.cmp_abs(y) {
            Ordering::Less => return below_one,
            Ordering::Equal => return unit,
            Ordering::Greater => {}
        }
    }
    let room = n - m + 1;
    scratch(m, |rem| unsafe {
        if room <= 2 {
            let mut q = [0; 3];
            let size = divide(q.as_mut_ptr(), rem, x, v);
            return fresh(neg, &q[..size]);
        }
        let made = Made::new(room + x.neg as usize);
        let size = divide(made.digits(), rem, x, v);
        made.finish(neg, size)
    })
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn remainder(a: i64, b: i64) -> i64 {
    if a == ZERO {
        return ZERO;
    }
    let (mut l, mut r) = (0, 0);
    let x = unsafe { Operand::read(a, &mut l) };
    let y = unsafe { Operand::read(b, &mut r) };
    let (u, v) = (x.d, y.d);
    let (n, m) = (u.len(), v.len());
    reach(m + 1);
    if m == 1 {
        let rem = if n == 1 {
            u[0] % v[0]
        } else {
            unsafe { __gmpn_mod_1(u.as_ptr(), n, v[0]) }
        };
        return single(false, if x.neg && rem != 0 { v[0] - rem } else { rem });
    }
    let order = x.cmp_abs(y);
    if order == Ordering::Equal {
        return ZERO;
    }
    if order == Ordering::Less && !x.neg {
        return fresh(false, u);
    }
    let made = Made::new(m);
    let p = made.digits();
    unsafe {
        let size = if order == Ordering::Less {
            difference(p, v, u.as_ptr(), n)
        } else {
            scratch(n - m + 1, |q| {
                __gmpn_tdiv_qr(q, p, 0, u.as_ptr(), n, v.as_ptr(), m)
            });
            let size = trim(p, m);
            if x.neg && size > 0 {
                difference(p, v, p, size)
            } else {
                size
            }
        };
        made.finish(false, size)
    }
}
