// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! A signed 63-bit integer is the odd word 2x+1. Any other value is the
//! address of a counted cell of normalized, least-significant-first limbs.
//! Only compiler-generated callers supply these words. The targets share
//! the cell layout, canonicalization and immediate arithmetic. Their large
//! operations use the host's limb library and allocator.

use crate::memory;
use core::{cmp::Ordering, mem, slice};

#[path = "numeric/bitwise.rs"]
pub(crate) mod bitwise;
pub(crate) use bitwise::Logic;

#[path = "numeric/numeral.rs"]
mod numeral;

#[cfg(not(target_arch = "wasm64"))]
use crate::numeric as limbs;
#[cfg(target_arch = "wasm64")]
use crate::wasm::integer as limbs;

pub(crate) const ZERO: i64 = 1;
pub(crate) const ONE: i64 = 3;
pub(crate) const LIMIT: u64 = 1 << 62;

#[repr(C)]
pub(crate) struct Big {
    pub(crate) count: u32,
    pub(crate) info: u32,
    pub(crate) size: i64,
}

const _: () = {
    assert!(mem::size_of::<Big>() == 16);
    assert!(mem::align_of::<Big>() == 8);
    assert!(mem::size_of::<usize>() == 8);
};

// One word of scratch per immediate. For a cell we borrow only the
// immutable payload, never the mutable reference count. Zero has no limbs.
#[derive(Clone, Copy)]
pub(crate) struct Operand<'a> {
    pub(crate) neg: bool,
    pub(crate) d: &'a [u64],
}

impl<'a> Operand<'a> {
    // A cell must remain live and immutable for the duration of this borrow.
    pub(crate) unsafe fn read(word: i64, scratch: &'a mut u64) -> Self {
        if word & 1 != 0 {
            *scratch = (word >> 1).unsigned_abs();
            let d = &slice::from_ref(scratch)[..usize::from(word != ZERO)];
            return Self { neg: word < 0, d };
        }
        let p = word as *const Big;
        unsafe {
            let size = (*p).size;
            Self {
                neg: size < 0,
                d: slice::from_raw_parts(p.add(1).cast(), size.unsigned_abs() as usize),
            }
        }
    }

    pub(crate) fn cmp_abs(self, rhs: Self) -> Ordering {
        self.d
            .len()
            .cmp(&rhs.d.len())
            .then_with(|| self.d.iter().rev().cmp(rhs.d.iter().rev()))
    }
}

// GMP stores the signed limb count in an int. Calling it with a larger
// result bound can raise SIGFPE instead of the runtime's OOM ending.
pub(crate) fn reach(n: usize) {
    if n > i32::MAX as usize {
        memory::oom();
    }
}

fn new_big(room: usize) -> *mut Big {
    reach(room);
    unsafe { memory::new_cell(mem::size_of::<Big>() + 8 * room).cast() }
}

// The first n limbs of p are initialized.
pub(crate) unsafe fn trim(p: *const u64, mut n: usize) -> usize {
    while n != 0 && unsafe { *p.add(n - 1) } == 0 {
        n -= 1;
    }
    n
}

pub(crate) fn fresh(neg: bool, d: &[u64]) -> i64 {
    match d {
        [] => ZERO,
        [n] => single(neg, *n),
        _ => {
            let made = Made::new(d.len());
            unsafe {
                made.digits().copy_from_nonoverlapping(d.as_ptr(), d.len());
                made.finish(neg, d.len())
            }
        }
    }
}

// A cell has room for the operation's bound. Only its significant limbs
// become visible, or the cell is freed immediately if the answer fits a tag.
pub(crate) struct Made(*mut Big);

impl Made {
    pub(crate) fn new(room: usize) -> Self {
        Self(new_big(room))
    }

    pub(crate) fn digits(&self) -> *mut u64 {
        self.0.wrapping_add(1).cast()
    }

    // The first n limbs must be initialized and normalized.
    pub(crate) unsafe fn finish(self, neg: bool, n: usize) -> i64 {
        unsafe {
            if n <= 1 {
                let low = if n == 0 { 0 } else { self.digits().read() };
                if let Some(word) = immediate(neg, low) {
                    memory::free_cell(self.0.cast());
                    return word;
                }
            }
            (*self.0).size = if neg { -(n as i64) } else { n as i64 };
            self.0 as i64
        }
    }
}

#[inline]
pub(crate) fn immediate(neg: bool, n: u64) -> Option<i64> {
    if n < LIMIT + neg as u64 {
        Some(idris_rt_small_word(if neg {
            -(n as i64)
        } else {
            n as i64
        }))
    } else {
        None
    }
}

#[inline(never)]
#[cold]
fn large(neg: bool, n: u64) -> i64 {
    let cell = new_big(1);
    unsafe {
        cell.add(1).cast::<u64>().write(n);
        (*cell).size = if neg { -1 } else { 1 };
    }
    cell as i64
}

#[inline]
pub(crate) fn single(neg: bool, n: u64) -> i64 {
    immediate(neg, n).unwrap_or_else(|| large(neg, n))
}

// The pinned compiler warns for export inlining at Rust call sites, but
// emits alwaysinline in the bitcode that the program's LLVM link consumes.
#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) extern "C" fn idris_rt_small_word(v: i64) -> i64 {
    (v << 1) | 1
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) extern "C" fn idris_rt_big_from_int_s(v: i64) -> i64 {
    if (v as u64).wrapping_add(LIMIT) < 2 * LIMIT {
        idris_rt_small_word(v)
    } else {
        large(v < 0, v.unsigned_abs())
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) extern "C" fn idris_rt_big_from_int_u(v: u64) -> i64 {
    single(false, v)
}

#[inline(never)]
#[cold]
unsafe fn to_int_large(v: i64) -> i64 {
    let p = v as *const Big;
    unsafe {
        let low = p.add(1).cast::<i64>().read();
        if (*p).size < 0 {
            low.wrapping_neg()
        } else {
            low
        }
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) unsafe extern "C" fn idris_rt_big_to_int(v: i64) -> i64 {
    if v & 1 != 0 {
        return v >> 1;
    }
    unsafe { to_int_large(v) }
}

#[inline(never)]
#[cold]
unsafe fn compare_mixed(a: i64, b: i64) -> i32 {
    let a_big = (a & 1) == 0;
    let p = (if a_big { a } else { b }) as *const Big;
    let neg = unsafe { (*p).size < 0 };
    if a_big ^ neg { 1 } else { -1 }
}

#[inline(never)]
#[cold]
unsafe fn compare_large(a: i64, b: i64) -> i32 {
    if a == b {
        return 0;
    }
    let (mut l, mut r) = (0, 0);
    let x = unsafe { Operand::read(a, &mut l) };
    let y = unsafe { Operand::read(b, &mut r) };
    match (x.neg, y.neg) {
        (true, false) => -1,
        (false, true) => 1,
        (false, false) => x.cmp_abs(y) as i32,
        (true, true) => y.cmp_abs(x) as i32,
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) unsafe extern "C" fn idris_rt_big_cmp(a: i64, b: i64) -> i32 {
    if a == b {
        return 0;
    }
    if a & b & 1 != 0 {
        return if a < b { -1 } else { 1 };
    }
    // Canonical normalization keeps all values in [-2^62, 2^62-1] immediate
    // (odd) and all heap cells strictly outside that range (even). When one
    // operand is immediate and the other is a heap cell, they can never be
    // equal and the heap cell's sign fixes their order without limb compares.
    if (a | b) & 1 != 0 {
        let r = unsafe { compare_mixed(a, b) };
        unsafe { core::hint::assert_unchecked(r != 0) };
        return r;
    }
    unsafe { compare_large(a, b) }
}

// For tagged inputs the signed overflow flag on 2(x +/- y)+1 or
// 2xy is precisely the test for leaving the 63-bit range.
#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) unsafe extern "C" fn idris_rt_big_add(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0
        && let Some(v) = a.checked_add(b - 1)
    {
        return v;
    }
    unsafe { limbs::sum(a, b, false) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) unsafe extern "C" fn idris_rt_big_sub(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0
        && let Some(v) = a.checked_sub(b - 1)
    {
        return v;
    }
    unsafe { limbs::sum(a, b, true) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) unsafe extern "C" fn idris_rt_big_mul(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0
        && let Some(v) = (a >> 1).checked_mul(b - 1)
    {
        return v | 1;
    }
    unsafe { limbs::mul(a, b) }
}

#[inline(never)]
#[cold]
unsafe fn pred_large(v: i64) -> i64 {
    unsafe {
        if (*(v as *const Big)).size < 0 {
            ZERO
        } else {
            limbs::sum(v, ONE, true)
        }
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) unsafe extern "C" fn idris_rt_big_pred(v: i64) -> i64 {
    if v & 1 != 0 {
        return if v > ZERO { v - 2 } else { ZERO };
    }
    unsafe { pred_large(v) }
}

#[inline(never)]
#[cold]
unsafe fn nat_from_large(v: i64) -> i64 {
    let p = v as *mut Big;
    unsafe {
        if (*p).size < 0 {
            return ZERO;
        }
        memory::inc_cell(p.cast());
    }
    v
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
pub(crate) unsafe extern "C" fn idris_rt_nat_from_big(v: i64) -> i64 {
    if v & 1 != 0 {
        return v.max(ZERO);
    }
    unsafe { nat_from_large(v) }
}

#[inline(never)]
#[cold]
unsafe fn negate(a: i64) -> i64 {
    let mut scratch = 0;
    let x = unsafe { Operand::read(a, &mut scratch) };
    fresh(!x.neg, x.d)
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
unsafe extern "C" fn idris_rt_big_neg(a: i64) -> i64 {
    if a & 1 != 0
        && let Some(v) = 2i64.checked_sub(a)
    {
        return v;
    }
    unsafe { negate(a) }
}

// Lowering excludes a zero divisor. The least immediate over -1 fits
// i64 but becomes the least positive cell.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_big_div(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0 {
        return idris_rt_big_from_int_s((a >> 1).div_euclid(b >> 1));
    }
    unsafe { limbs::quotient(a, b) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_big_mod(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0 {
        return idris_rt_small_word((a >> 1).rem_euclid(b >> 1));
    }
    unsafe { limbs::remainder(a, b) }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_big_from_double(x: f64) -> i64 {
    // Lowering checks finiteness. Every double inside these bounds
    // truncates into an immediate, including the negative endpoint.
    if (-(LIMIT as f64)..LIMIT as f64).contains(&x) {
        return idris_rt_small_word(x as i64);
    }
    limbs::from_double(x)
}

// Keep the most significant 64 bits plus a sticky bit. The integer cast
// then rounds once to nearest, ties to even. The final power of two is
// exact, and more than 16 limbs already guarantees overflow.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn idris_rt_big_to_double(v: i64) -> f64 {
    if v & 1 != 0 {
        return (v >> 1) as f64;
    }
    let mut scratch = 0;
    let Operand { neg, d } = unsafe { Operand::read(v, &mut scratch) };
    let magnitude = match d.len() {
        1 => d[0] as f64,
        n if n > 16 => f64::INFINITY,
        n => {
            let shift = 64 * (n - 1) - d[n - 1].leading_zeros() as usize;
            let (limb, bits) = (shift / 64, shift % 64);
            let mut high = d[limb] >> bits;
            if bits != 0 {
                high |= d[limb + 1] << (64 - bits);
            }
            let sticky = (d[limb] & ((1 << bits) - 1)) != 0 || d[..limb].iter().any(|&x| x != 0);
            ((high | sticky as u64) as f64) * f64::from_bits(((1023 + shift) as u64) << 52)
        }
    };
    if neg { -magnitude } else { magnitude }
}

// Truncate a finite binary64 toward zero, then wrap modulo 2^64. Lowering
// checks finiteness. Zero and subnormals lie below one.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn idris_rt_to_int(x: f64) -> i64 {
    let bits = x.to_bits();
    let exp = ((bits >> 52) & 2047) as i32 - (1023 + 52);
    let m = (bits & ((1 << 52) - 1)) | (1 << 52);
    let low = if exp >= 0 {
        m.unbounded_shl(exp as u32)
    } else {
        m.unbounded_shr((-exp) as u32)
    };
    if bits >> 63 != 0 {
        low.wrapping_neg() as i64
    } else {
        low as i64
    }
}
