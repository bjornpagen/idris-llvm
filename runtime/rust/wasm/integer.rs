// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Freestanding limb operations on the same counted words as native code.
//! The JS boundary never accepts a cell address or an encoded Integer.

use crate::{memory, strings::Str, word::*};
use core::{cmp::Ordering, slice};

#[inline(never)]
pub(crate) unsafe fn sum(a: i64, b: i64, subtract: bool) -> i64 {
    let (mut x, mut y) = (0, 0);
    let left = unsafe { Operand::read(a, &mut x) };
    let mut right = unsafe { Operand::read(b, &mut y) };
    right.neg ^= subtract;
    let diff = left.neg != right.neg;
    let (negative, large, small) = match left.cmp_abs(right) {
        Ordering::Equal if diff => return ZERO,
        Ordering::Less => (right.neg, right.d, left.d),
        _ => (left.neg, left.d, right.d),
    };
    let made = Made::new(large.len() + usize::from(!diff));
    let digits = made.digits();
    let mut carry = false;
    let mut size = 0;
    for (i, &digit) in large.iter().enumerate() {
        let rhs = small.get(i).copied().unwrap_or(0);
        let (v, next) = if diff {
            digit.borrowing_sub(rhs, carry)
        } else {
            digit.carrying_add(rhs, carry)
        };
        unsafe { digits.add(i).write(v) };
        carry = next;
        if v != 0 {
            size = i + 1;
        }
    }
    if carry && !diff {
        unsafe { digits.add(large.len()).write(1) };
        size = large.len() + 1;
    }
    unsafe { made.finish(negative, size) }
}

#[inline(never)]
pub(crate) unsafe fn mul(a: i64, b: i64) -> i64 {
    if a == ZERO || b == ZERO {
        return ZERO;
    }
    let (mut x, mut y) = (0, 0);
    let left = unsafe { Operand::read(a, &mut x) };
    let right = unsafe { Operand::read(b, &mut y) };
    let n = left.d.len() + right.d.len();
    let made = Made::new(n);
    let dst = made.digits();
    // Each row initializes its new high limb. A full product plus both
    // the previous limb and a carry fits exactly in a double-width word.
    unsafe { dst.write_bytes(0, right.d.len()) };
    for (i, &l) in left.d.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &r) in right.d.iter().enumerate() {
            let slot = unsafe { dst.add(i + j) };
            let acc = u128::from(l) * u128::from(r)
                + u128::from(unsafe { slot.read() })
                + u128::from(carry);
            unsafe { slot.write(acc as u64) };
            carry = (acc >> 64) as u64;
        }
        unsafe { dst.add(i + right.d.len()).write(carry) };
    }
    let size = n - usize::from(unsafe { dst.add(n - 1).read() } == 0);
    unsafe { made.finish(left.neg != right.neg, size) }
}

// A decimal chunk times 2^32 plus the incoming carry fits in one u64.
unsafe fn decimal(v: i64, consume: impl FnOnce(bool, &[u32]) -> usize) -> usize {
    const BASE: u64 = 1_000_000_000;
    let mut scratch = 0;
    let Operand { neg, d } = unsafe { Operand::read(v, &mut scratch) };
    let mut local = [0u32; 3];
    let chunks = if d.len() <= 1 {
        &mut local[..]
    } else {
        let count = d.len().checked_mul(3).unwrap();
        let base = unsafe { memory::allocate(count.checked_mul(4).unwrap()).cast::<u32>() };
        unsafe {
            base.write_bytes(0, count);
            slice::from_raw_parts_mut(base, count)
        }
    };
    let mut n = 1;
    for &digit in d.iter().rev() {
        for mut carry in [digit >> 32, digit & 0xffff_ffff] {
            for chunk in &mut chunks[..n] {
                let part = (u64::from(*chunk) << 32) + carry;
                *chunk = (part % BASE) as u32;
                carry = part / BASE;
            }
            while carry > 0 {
                chunks[n] = (carry % BASE) as u32;
                carry /= BASE;
                n += 1;
            }
        }
    }
    let result = consume(neg, &chunks[..n]);
    if d.len() > 1 {
        unsafe { memory::release(chunks.as_mut_ptr().cast()) };
    }
    result
}

fn width(negative: bool, chunks: &[u32]) -> usize {
    let top = chunks.len() - 1;
    9 * top + chunks[top].checked_ilog10().unwrap_or(0) as usize + 1 + usize::from(negative)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_text_bytes_big(v: i64) -> usize {
    unsafe { decimal(v, width) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_big(s: *mut Str, at: usize, v: i64) -> usize {
    unsafe {
        decimal(v, |negative, chunks| {
            let end = at.checked_add(width(negative, chunks)).unwrap();
            assert!(end <= (*s).bytes);
            let dst = Str::data(s).cast_mut();
            let mut i = end;
            for &chunk in chunks {
                let mut n = chunk;
                let first = (at + usize::from(negative)).max(i.saturating_sub(9));
                while i > first {
                    i -= 1;
                    dst.add(i).write(b'0' + (n % 10) as u8);
                    n /= 10;
                }
            }
            if negative {
                dst.add(at).write(b'-');
            }
            end
        })
    }
}

// A double outside the tag range has a nonnegative binary exponent.
// Its significand fits a single word and left shift is exact.
pub(crate) fn from_double(x: f64) -> i64 {
    let bits = x.to_bits();
    let shift = ((bits >> 52) & 2047) as usize - (1023 + 52);
    let mantissa = (bits & ((1 << 52) - 1)) | (1 << 52);
    let magnitude = Operand {
        neg: x.is_sign_negative(),
        d: slice::from_ref(&mantissa),
    };
    bitwise::up(magnitude, shift / 64, (shift % 64) as u32)
}

// The common numeral reader already validated the entire literal. Pack
// power-of-two digits from the right. For base ten, multiply the limb
// array once per 19 digits, the most whose power fits a word.
pub(crate) fn from_digits(neg: bool, base: u8, digits: &[u8]) -> i64 {
    let bits = if base == 10 {
        4
    } else {
        base.trailing_zeros() as usize
    };
    let room = digits.len().div_ceil(64) * bits;
    let made = Made::new(room);
    let p = made.digits();
    let mut n = 0;
    if base == 10 {
        let mut chunk = 0;
        let mut scale = 1u64;
        for &c in digits {
            if c == b'_' {
                continue;
            }
            chunk = chunk * 10 + (c - b'0') as u64;
            scale *= 10;
            if scale == 10_000_000_000_000_000_000 {
                unsafe { append(p, &mut n, scale, chunk) };
                scale = 1;
                chunk = 0;
            }
        }
        if scale != 1 {
            unsafe { append(p, &mut n, scale, chunk) };
        }
    } else {
        let mut chunk = 0u64;
        let mut shift = 0;
        for &c in digits.iter().rev() {
            if c == b'_' {
                continue;
            }
            let value = if c <= b'9' {
                c - b'0'
            } else {
                (c | 32) - b'a' + 10
            } as u64;
            chunk |= value << shift;
            shift += bits;
            if shift >= 64 {
                unsafe { p.add(n).write(chunk) };
                n += 1;
                shift -= 64;
                chunk = value >> (bits - shift);
            }
        }
        if shift != 0 {
            unsafe { p.add(n).write(chunk) };
            n += 1;
        }
        n = unsafe { trim(p, n) };
    }
    unsafe { made.finish(neg, n) }
}

unsafe fn append(p: *mut u64, n: &mut usize, scale: u64, chunk: u64) {
    let mut carry = chunk;
    for i in 0..*n {
        let digit = unsafe { p.add(i) };
        let product = unsafe { digit.read() } as u128 * scale as u128 + carry as u128;
        unsafe { digit.write(product as u64) };
        carry = (product >> 64) as u64;
    }
    if carry != 0 {
        unsafe { p.add(*n).write(carry) };
        *n += 1;
    }
}

pub(crate) unsafe fn shift_left(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    let mut carry = 0;
    for (i, &limb) in d.iter().enumerate() {
        unsafe { p.add(i).write((limb << bits) | carry) };
        carry = limb >> (64 - bits);
    }
    carry
}

pub(crate) unsafe fn shift_right(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    let mut carry = 0;
    for (i, &limb) in d.iter().enumerate().rev() {
        unsafe { p.add(i).write((limb >> bits) | carry) };
        carry = limb << (64 - bits);
    }
    carry
}

pub(crate) unsafe fn increment(p: *mut u64, n: usize) -> u64 {
    for i in 0..n {
        let digit = unsafe { p.add(i) };
        let sum = unsafe { digit.read() }.wrapping_add(1);
        unsafe { digit.write(sum) };
        if sum != 0 {
            return 0;
        }
    }
    1
}

// A negative magnitude becomes infinite two's complement by complementing
// each limb and adding one from the low end. The same transform restores
// the sign-magnitude result. One sign extension limb holds a final carry.
struct Complement {
    mask: u64,
    carry: bool,
}

impl Complement {
    fn new(neg: bool) -> Self {
        Self {
            mask: 0u64.wrapping_sub(neg as u64),
            carry: neg,
        }
    }

    fn next(&mut self, digit: u64) -> u64 {
        let (value, carry) = (digit ^ self.mask).overflowing_add(self.carry as u64);
        self.carry = carry;
        value
    }
}

#[inline(never)]
pub(crate) unsafe fn combine(a: i64, b: i64, op: Logic) -> i64 {
    let (mut l, mut r) = (0, 0);
    let x = unsafe { Operand::read(a, &mut l) };
    let y = unsafe { Operand::read(b, &mut r) };
    let apply = |u: u64, v: u64| match op {
        Logic::And => u & v,
        Logic::Or => u | v,
        Logic::Xor => u ^ v,
    };
    let neg = apply(x.neg as u64, y.neg as u64) != 0;
    let (mut left, mut right, mut result) = (
        Complement::new(x.neg),
        Complement::new(y.neg),
        Complement::new(neg),
    );
    let room = x.d.len().max(y.d.len()) + neg as usize;
    let made = Made::new(room);
    let mut n = 0;
    for i in 0..room {
        let u = left.next(x.d.get(i).copied().unwrap_or(0));
        let v = right.next(y.d.get(i).copied().unwrap_or(0));
        let digit = result.next(apply(u, v));
        unsafe { made.digits().add(i).write(digit) };
        if digit != 0 {
            n = i + 1;
        }
    }
    unsafe { made.finish(neg, n) }
}

// Wasm64 has exact 64-by-64 division. Working in base 2^32 keeps a
// two-digit estimate and a single-digit product in those instructions.
fn halves(d: &[u64]) -> &[u32] {
    // WebAssembly memory is little-endian. No copy or alignment change
    // is needed to read an immutable limb as a pair of low/high halves.
    let digits = unsafe { slice::from_raw_parts(d.as_ptr().cast::<u32>(), d.len() * 2) };
    match digits {
        [rest @ .., 0] => rest,
        _ => digits,
    }
}

fn normalize(dst: &mut [u32], src: &[u32], shift: u32) -> u32 {
    let mut high = 0;
    for (slot, &low) in dst.iter_mut().zip(src) {
        *slot = (low << shift) | high;
        high = low.unbounded_shr(32 - shift);
    }
    high
}

// Divide one m+1 digit window by v and retain its remainder in place.
// The leading bit of v is set. Its top two digits bound the estimate to
// the answer or one more, so one borrow needs exactly one add-back.
fn quotient_digit(u: &mut [u32], v: &[u32]) -> u32 {
    let m = v.len();
    let top = (u[m] as u64) << 32 | u[m - 1] as u64;
    let high = v[m - 1] as u64;
    let mut q = (top / high).min(u32::MAX as u64);
    if m >= 2 {
        let mut rem = top - q * high;
        while rem <= u32::MAX as u64 && q * v[m - 2] as u64 > ((rem << 32) | u[m - 2] as u64) {
            q -= 1;
            rem += high;
        }
    }
    let mut carry = 0u64;
    for (digit, &den) in u.iter_mut().zip(v) {
        let product = q * den as u64 + carry;
        let (diff, borrow) = digit.overflowing_sub(product as u32);
        *digit = diff;
        carry = (product >> 32) + borrow as u64;
    }
    if (u[m] as u64) < carry {
        q -= 1;
        let mut carry = false;
        for (digit, &den) in u.iter_mut().zip(v) {
            (*digit, carry) = digit.carrying_add(den, carry);
        }
    }
    q as u32
}

#[inline(never)]
fn divide<const REM: bool>(x: Operand<'_>, y: Operand<'_>) -> i64 {
    let neg = !REM && x.neg != y.neg;
    let (a, b) = (halves(x.d), halves(y.d));
    let m = b.len();
    // A smaller dividend needs just one window, whose quotient is zero.
    let n = a.len().max(m);
    let room = if REM {
        y.d.len()
    } else {
        (n - m + 2).div_ceil(2)
    };
    let made = Made::new(room);
    let p = made.digits();
    unsafe {
        p.write_bytes(0, room);
        let output = slice::from_raw_parts_mut(p.cast::<u32>(), room * 2);
        // Allocate scratch last so it can be released before returning.
        let count = n + 1 + m;
        let block = memory::allocate(count * 4);
        block.write_bytes(0, count * 4);
        let (u, v) = slice::from_raw_parts_mut(block.cast::<u32>(), count).split_at_mut(n + 1);
        let shift = b[m - 1].leading_zeros();
        normalize(v, b, shift);
        u[a.len()] = normalize(u, a, shift);
        for i in (0..=n - m).rev() {
            let q = quotient_digit(&mut u[i..=i + m], v);
            if !REM {
                output[i] = q;
            }
        }
        // Euclidean division adjusts only a negative dividend with a
        // nonzero residual. Perform |b|-R before undoing normalization.
        let adjust = x.neg && u[..m].iter().any(|&v| v != 0);
        if REM {
            if adjust {
                let mut borrow = false;
                for (digit, &den) in u.iter_mut().zip(v.iter()) {
                    (*digit, borrow) = den.borrowing_sub(*digit, borrow);
                }
            }
            let mut carry = 0;
            for i in (0..m).rev() {
                output[i] = (u[i] >> shift) | carry;
                carry = u[i].unbounded_shl(32 - shift);
            }
        } else if adjust {
            increment(p, room);
        }
        memory::release(block);
        made.finish(neg, trim(p, room))
    }
}

unsafe fn euclidean<const REM: bool>(a: i64, b: i64) -> i64 {
    if a == ZERO {
        return ZERO;
    }
    let (mut l, mut r) = (0, 0);
    let x = unsafe { Operand::read(a, &mut l) };
    let y = unsafe { Operand::read(b, &mut r) };
    if let ([u], [v]) = (x.d, y.d) {
        let rem = u % v;
        let adjust = x.neg && rem != 0;
        return if REM {
            single(false, if adjust { v - rem } else { rem })
        } else {
            single(x.neg != y.neg, u / v + adjust as u64)
        };
    }
    if x.d.len() < y.d.len() {
        if REM {
            return if x.neg {
                unsafe { sum(a, b, y.neg) }
            } else {
                fresh(false, x.d)
            };
        }
        return if !x.neg {
            ZERO
        } else if y.neg {
            ONE
        } else {
            -1
        };
    }
    divide::<REM>(x, y)
}

pub(crate) unsafe fn quotient(a: i64, b: i64) -> i64 {
    unsafe { euclidean::<false>(a, b) }
}

pub(crate) unsafe fn remainder(a: i64, b: i64) -> i64 {
    unsafe { euclidean::<true>(a, b) }
}
