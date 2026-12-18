// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{
    limbs::{combine, increment, shift_left, shift_right},
    *,
};

#[derive(Clone, Copy)]
pub(crate) enum Logic {
    And,
    Or,
    Xor,
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
unsafe extern "C" fn idris_rt_big_and(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0 {
        return a & b;
    }
    unsafe { combine(a, b, Logic::And) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
unsafe extern "C" fn idris_rt_big_or(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0 {
        return a | b;
    }
    unsafe { combine(a, b, Logic::Or) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
unsafe extern "C" fn idris_rt_big_xor(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0 {
        return (a ^ b) | 1;
    }
    unsafe { combine(a, b, Logic::Xor) }
}

#[inline]
fn small_up(v: i64, k: u64) -> Option<i64> {
    if k >= 63 {
        return None;
    }
    let shifted = (v - 1) << k;
    (shifted >> k == v - 1).then_some(shifted | 1)
}

pub(crate) fn up(x: Operand<'_>, whole: usize, bits: u32) -> i64 {
    let mut n = x.d.len() + whole;
    let made = Made::new(n + usize::from(bits != 0));
    unsafe {
        let p = made.digits();
        p.write_bytes(0, whole);
        if bits == 0 {
            p.add(whole)
                .copy_from_nonoverlapping(x.d.as_ptr(), x.d.len());
        } else {
            let top = shift_left(p.add(whole), x.d, bits);
            p.add(n).write(top);
            n += usize::from(top != 0);
        }
        made.finish(x.neg, n)
    }
}

// A negative right shift rounds down. Increment the magnitude exactly
// when some discarded bit is set, including entirely discarded limbs.
fn down(x: Operand<'_>, whole: usize, bits: u32) -> i64 {
    if whole >= x.d.len() {
        return if x.neg { -1 } else { ZERO };
    }
    let (low, kept) = x.d.split_at(whole);
    let mut n = kept.len();
    reach(n + 1);
    let round = |out: u64| x.neg && (out != 0 || low.iter().any(|&digit| digit != 0));
    if n == 1 {
        let v = kept[0] >> bits;
        if !round(kept[0] & ((1 << bits) - 1)) {
            return single(x.neg, v);
        }
        if let Some(value) = v.checked_add(1) {
            return single(true, value);
        }
        return super::fresh(true, &[0, 1]);
    }
    // Carry out of all kept limbs requires an exact whole-limb shift.
    let made = Made::new(n + usize::from(x.neg && bits == 0 && whole != 0));
    let p = made.digits();
    unsafe {
        let out = if bits == 0 {
            p.copy_from_nonoverlapping(kept.as_ptr(), n);
            0
        } else {
            shift_right(p, kept, bits)
        };
        if round(out) && increment(p, n) != 0 {
            p.add(n).write(1);
            n += 1;
        }
        made.finish(x.neg, trim(p, n))
    }
}

// Large counts saturate. They exhaust every right shift and take any
// nonzero left shift beyond GMP's representable result size.
#[inline(never)]
#[cold]
unsafe fn shift(v: i64, amount: i64, left: bool) -> i64 {
    if v == ZERO {
        return ZERO;
    }
    let (negative, k) = if amount & 1 != 0 {
        (amount < 0, (amount >> 1).unsigned_abs())
    } else {
        (unsafe { (*(amount as *const Big)).size < 0 }, u64::MAX)
    };
    let left = left ^ negative;
    if v & 1 != 0 {
        if !left {
            return (v >> k.min(63)) | 1;
        }
        if let Some(value) = small_up(v, k) {
            return value;
        }
    }
    let mut scratch = 0;
    let x = unsafe { Operand::read(v, &mut scratch) };
    let (whole, bits) = ((k / 64) as usize, (k % 64) as u32);
    if left {
        up(x, whole, bits)
    } else {
        down(x, whole, bits)
    }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
unsafe extern "C" fn idris_rt_big_shl(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0
        && let Some(v) = small_up(a, (b >> 1) as u64)
    {
        return v;
    }
    unsafe { shift(a, b, true) }
}

#[unsafe(no_mangle)]
#[expect(unused_attributes)]
#[inline(always)]
unsafe extern "C" fn idris_rt_big_shr(a: i64, b: i64) -> i64 {
    if a & b & 1 != 0 && b >= ZERO {
        return (a >> (b >> 1).min(63)) | 1;
    }
    unsafe { shift(a, b, false) }
}
