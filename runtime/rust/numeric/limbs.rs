// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

// Pure-Rust 64-bit multi-precision limb engine (shared native + Wasm64).
// - Zero-alloc stack scratch (`<= 2048L` top-level, `<= 128L` Knuth-D).
// - `aarch64` inline asm (`mul_6`/`mul_4` + `add_n_raw`, carry-in-NZCV `mul_1_raw`,
//   4-way `add_n_raw`/`sub_n_raw`/`addmul_1_raw`/`submul_1_raw`), `x86_64` `mulx`
//   `addmul_1_raw` (`bmi2`+`adx`), and portable `u128` fallback (`wasm64`).
// - Subtractive Karatsuba and Bodrato Toom-3 multiplication.
// - Möller–Granlund precomputed reciprocal division + Burnikel–Ziegler D&C.
// - `O(M(n) log n)` D&C base-`10^19` formatting with `const fn` `.rodata` powers
//   and `O(1)` 64-bit interval `exact_dec_len` (zero `libm`/`f64`).

use crate::{memory, strings::{Decimal, Str}, word::*};
use core::{cmp::Ordering, mem::MaybeUninit, slice};

const KARATSUBA_THRESHOLD: usize = 33;
const TOOM3_THRESHOLD: usize = 136;
const BZ_DIV_LIMIT: usize = 48;
const DEC_DC_THRESHOLD: usize = 12;
const BASE19: u64 = 10_000_000_000_000_000_000;
const INV_BASE19: u64 = 0xd83c_94fb_6d2a_c34a;
const INV3: u64 = 0xaaaa_aaaa_aaaa_aaab;

// Exact floor((2^19 - 1) / (2 * (256 + i) + 1)) for Möller–Granlund invert_limb.
const INV_TAB: [u16; 256] = [
    1022,1018,1014,1010,1006,1002,998,994,991,987,983,979,976,972,969,965,
    961,958,954,951,948,944,941,937,934,931,927,924,921,918,914,911,
    908,905,902,899,896,893,890,887,884,881,878,875,872,869,866,863,
    860,858,855,852,849,846,844,841,838,836,833,830,828,825,823,820,
    817,815,812,810,807,805,802,800,798,795,793,790,788,786,783,781,
    779,776,774,772,769,767,765,763,760,758,756,754,752,750,747,745,
    743,741,739,737,735,733,731,729,727,725,723,721,719,717,715,713,
    711,709,707,705,703,701,699,698,696,694,692,690,688,687,685,683,
    681,680,678,676,674,673,671,669,667,666,664,662,661,659,657,656,
    654,652,651,649,648,646,644,643,641,640,638,637,635,633,632,630,
    629,627,626,624,623,621,620,618,617,616,614,613,611,610,608,607,
    606,604,603,601,600,599,597,596,595,593,592,591,589,588,587,585,
    584,583,581,580,579,578,576,575,574,572,571,570,569,568,566,565,
    564,563,561,560,559,558,557,555,554,553,552,551,550,548,547,546,
    545,544,543,542,541,539,538,537,536,535,534,533,532,531,530,529,
    527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512,
];

const DIGITS2: &[u8; 200] = b"0001020304050607080910111213141516171819\
20212223242526272829303132333435363738394041424344454647484950515253545556575859\
60616263646566676869707172737475767778798081828384858687888990919293949596979899";

// Self-proving .rodata (10^19)^(2^k) powers (0 init, 0 TLS, 0 runtime squaring <= 512L).
const fn pow10_sqr<const N: usize>(a: &[u64]) -> [u64; N] {
    let mut out = [0u64; N];
    let mut i = 0;
    while i < a.len() {
        let mut c = 0u64;
        let mut j = 0;
        while j < a.len() {
            if i + j < N {
                let p = a[i] as u128 * a[j] as u128 + out[i + j] as u128 + c as u128;
                out[i + j] = p as u64;
                c = (p >> 64) as u64;
            }
            j += 1;
        }
        if i + a.len() < N { out[i + a.len()] = c; }
        i += 1;
    }
    out
}
const POW10_19_X1: [u64; 1] = [BASE19];
const POW10_19_X2: [u64; 2] = pow10_sqr(&POW10_19_X1);
const POW10_19_X4: [u64; 4] = pow10_sqr(&POW10_19_X2);
const POW10_19_X8: [u64; 8] = pow10_sqr(&POW10_19_X4);
const POW10_19_X16: [u64; 16] = pow10_sqr(&POW10_19_X8);
const POW10_19_X32: [u64; 32] = pow10_sqr(&POW10_19_X16);
const POW10_19_X64: [u64; 64] = pow10_sqr(&POW10_19_X32);
const POW10_19_X128: [u64; 127] = pow10_sqr(&POW10_19_X64);
const POW10_19_X256: [u64; 253] = pow10_sqr(&POW10_19_X128);

// ── Helpers & Scratch ─────────────────────────────────────────────────────────

#[inline(always)]
fn wide(neg: bool, n: u128) -> i64 {
    let hi = (n >> 64) as u64;
    if hi == 0 { return single(neg, n as u64); }
    let made = Made::new(2);
    unsafe { made.digits().write(n as u64); made.digits().add(1).write(hi); made.finish(neg, 2) }
}

#[inline(always)]
fn trim_len(s: &[u64]) -> usize {
    let mut n = s.len();
    while n != 0 && s[n - 1] == 0 { n -= 1; }
    n
}

#[inline]
fn cmp_slices(a: &[u64], b: &[u64]) -> Ordering {
    let (an, bn) = (trim_len(a), trim_len(b));
    an.cmp(&bn).then_with(|| {
        for i in (0..an).rev() {
            match a[i].cmp(&b[i]) { Ordering::Equal => {} ord => return ord }
        }
        Ordering::Equal
    })
}

#[inline(always)]
fn with_scratch_cap<const CAP: usize, T>(n: usize, f: impl FnOnce(&mut [u64]) -> T) -> T {
    if n <= CAP {
        let mut tmp = MaybeUninit::<[u64; CAP]>::uninit();
        return f(unsafe { slice::from_raw_parts_mut(tmp.as_mut_ptr().cast::<u64>(), n) });
    }
    unsafe {
        let p = memory::allocate(n * 8).cast::<u64>();
        let r = f(slice::from_raw_parts_mut(p, n));
        memory::release(p.cast());
        r
    }
}
#[inline(always)]
fn with_scratch_small<T>(n: usize, f: impl FnOnce(&mut [u64]) -> T) -> T { with_scratch_cap::<128, T>(n, f) }
#[inline(always)]
fn with_scratch<T>(n: usize, f: impl FnOnce(&mut [u64]) -> T) -> T { with_scratch_cap::<2048, T>(n, f) }

// ── Low-Level Multi-Limb Kernels ──────────────────────────────────────────────

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn add_n_raw(mut dst: *mut u64, mut a: *const u64, mut b: *const u64, n: usize) -> bool {
    let carry: u64;
    let blocks = n >> 2;
    let mut left = n & 3;
    unsafe {
        core::arch::asm!(
            "adds xzr, xzr, xzr", "cbz {blk}, 3f", "2:",
            "ldp x8, x9, [{ap}]", "ldp x10, x11, [{ap}, #16]", "add {ap}, {ap}, #32",
            "ldp x12, x13, [{bp}]", "ldp x14, x15, [{bp}, #16]", "add {bp}, {bp}, #32",
            "adcs x8, x8, x12", "adcs x9, x9, x13", "adcs x10, x10, x14", "adcs x11, x11, x15",
            "stp x8, x9, [{dp}]", "stp x10, x11, [{dp}, #16]", "add {dp}, {dp}, #32",
            "sub {blk}, {blk}, #1", "cbnz {blk}, 2b", "3:", "cset {c}, hs",
            dp = inout(reg) dst, ap = inout(reg) a, bp = inout(reg) b,
            blk = inout(reg) blocks => _, c = lateout(reg) carry,
            out("x8") _, out("x9") _, out("x10") _, out("x11") _,
            out("x12") _, out("x13") _, out("x14") _, out("x15") _, options(nostack),
        );
        let mut c = carry != 0;
        while left != 0 {
            let (v, next) = (*a).carrying_add(*b, c);
            dst.write(v); c = next;
            a = a.add(1); b = b.add(1); dst = dst.add(1); left -= 1;
        }
        c
    }
}

#[cfg(not(target_arch = "aarch64"))]
#[inline]
unsafe fn add_n_raw(dst: *mut u64, a: *const u64, b: *const u64, n: usize) -> bool {
    let mut c = false;
    for i in 0..n {
        let (v, next) = unsafe { (*a.add(i)).carrying_add(*b.add(i), c) };
        unsafe { dst.add(i).write(v) }; c = next;
    }
    c
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn sub_n_raw(mut dst: *mut u64, mut a: *const u64, mut b: *const u64, n: usize) -> bool {
    let borrow: u64;
    let blocks = n >> 2;
    let mut left = n & 3;
    unsafe {
        core::arch::asm!(
            "subs xzr, xzr, xzr", "cbz {blk}, 3f", "2:",
            "ldp x8, x9, [{ap}]", "ldp x10, x11, [{ap}, #16]", "add {ap}, {ap}, #32",
            "ldp x12, x13, [{bp}]", "ldp x14, x15, [{bp}, #16]", "add {bp}, {bp}, #32",
            "sbcs x8, x8, x12", "sbcs x9, x9, x13", "sbcs x10, x10, x14", "sbcs x11, x11, x15",
            "stp x8, x9, [{dp}]", "stp x10, x11, [{dp}, #16]", "add {dp}, {dp}, #32",
            "sub {blk}, {blk}, #1", "cbnz {blk}, 2b", "3:", "cset {c}, lo",
            dp = inout(reg) dst, ap = inout(reg) a, bp = inout(reg) b,
            blk = inout(reg) blocks => _, c = lateout(reg) borrow,
            out("x8") _, out("x9") _, out("x10") _, out("x11") _,
            out("x12") _, out("x13") _, out("x14") _, out("x15") _, options(nostack),
        );
        let mut br = borrow != 0;
        while left != 0 {
            let (v, next) = (*a).borrowing_sub(*b, br);
            dst.write(v); br = next;
            a = a.add(1); b = b.add(1); dst = dst.add(1); left -= 1;
        }
        br
    }
}

#[cfg(not(target_arch = "aarch64"))]
#[inline]
unsafe fn sub_n_raw(dst: *mut u64, a: *const u64, b: *const u64, n: usize) -> bool {
    let mut br = false;
    for i in 0..n {
        let (v, next) = unsafe { (*a.add(i)).borrowing_sub(*b.add(i), br) };
        unsafe { dst.add(i).write(v) }; br = next;
    }
    br
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn mul_1_raw(mut dst: *mut u64, mut a: *const u64, n: usize, w: u64) -> u64 {
    let mut carry: u64 = 0;
    let blocks = n >> 2;
    let mut left = n & 3;
    unsafe {
        if blocks != 0 {
            core::arch::asm!(
                "mov x16, xzr", "adds xzr, xzr, xzr", "2:",
                "ldp x8, x9, [{ap}]", "ldp x10, x11, [{ap}, #16]", "add {ap}, {ap}, #32",
                "mul x12, x8, {w}", "umulh x8, x8, {w}", "mul x13, x9, {w}", "umulh x9, x9, {w}",
                "mul x14, x10, {w}", "umulh x10, x10, {w}", "mul x15, x11, {w}", "umulh x11, x11, {w}",
                "adcs x12, x12, x16", "adcs x13, x13, x8", "adcs x14, x14, x9", "adcs x15, x15, x10",
                "mov x16, x11",
                "stp x12, x13, [{dp}]", "stp x14, x15, [{dp}, #16]", "add {dp}, {dp}, #32",
                "sub {blk}, {blk}, #1", "cbnz {blk}, 2b", "adc {c}, x16, xzr",
                dp = inout(reg) dst, ap = inout(reg) a, w = in(reg) w,
                blk = inout(reg) blocks => _, c = lateout(reg) carry,
                out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                out("x12") _, out("x13") _, out("x14") _, out("x15") _, out("x16") _, options(nostack),
            );
        }
        while left != 0 {
            let p = u128::from(*a) * u128::from(w) + u128::from(carry);
            dst.write(p as u64); carry = (p >> 64) as u64;
            a = a.add(1); dst = dst.add(1); left -= 1;
        }
    }
    carry
}

#[cfg(not(target_arch = "aarch64"))]
#[inline]
unsafe fn mul_1_raw(dst: *mut u64, a: *const u64, n: usize, w: u64) -> u64 {
    let mut c = 0u64;
    for i in 0..n {
        let p = u128::from(unsafe { *a.add(i) }) * u128::from(w) + u128::from(c);
        unsafe { dst.add(i).write(p as u64) }; c = (p >> 64) as u64;
    }
    c
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn addmul_1_raw(mut dst: *mut u64, mut a: *const u64, n: usize, w: u64) -> u64 {
    let mut carry: u64 = 0;
    let blocks = n >> 2;
    let mut left = n & 3;
    unsafe {
        if blocks != 0 {
            core::arch::asm!(
                "2:",
                "ldp x8, x9, [{ap}]", "ldp x10, x11, [{ap}, #16]", "add {ap}, {ap}, #32",
                "mul x12, x8, {w}", "umulh x8, x8, {w}", "mul x13, x9, {w}", "umulh x9, x9, {w}",
                "mul x14, x10, {w}", "umulh x10, x10, {w}", "mul x15, x11, {w}", "umulh x11, x11, {w}",
                "adds x12, x12, {c}", "adcs x13, x13, x8", "adcs x14, x14, x9", "adcs x15, x15, x10", "adc {c}, x11, xzr",
                "ldp x8, x9, [{dp}]", "ldp x10, x11, [{dp}, #16]",
                "adds x8, x8, x12", "adcs x9, x9, x13", "adcs x10, x10, x14", "adcs x11, x11, x15", "adc {c}, {c}, xzr",
                "stp x8, x9, [{dp}]", "stp x10, x11, [{dp}, #16]", "add {dp}, {dp}, #32",
                "sub {blk}, {blk}, #1", "cbnz {blk}, 2b",
                dp = inout(reg) dst, ap = inout(reg) a, w = in(reg) w,
                blk = inout(reg) blocks => _, c = inout(reg) carry,
                out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                out("x12") _, out("x13") _, out("x14") _, out("x15") _, options(nostack),
            );
        }
        while left != 0 {
            let p = u128::from(*a) * u128::from(w) + u128::from(*dst) + u128::from(carry);
            dst.write(p as u64); carry = (p >> 64) as u64;
            a = a.add(1); dst = dst.add(1); left -= 1;
        }
    }
    carry
}

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2", target_feature = "adx"))]
#[inline]
unsafe fn addmul_1_raw(dst: *mut u64, a: *const u64, n: usize, w: u64) -> u64 {
    let mut carry = 0u64;
    unsafe {
        if n != 0 {
            core::arch::asm!(
                "2:", "mulx r10, r9, [{a} + {i}*8]",
                "add r9, {c}", "adc r10, 0", "add [{d} + {i}*8], r9", "adc r10, 0",
                "mov {c}, r10", "add {i}, 1", "cmp {i}, {n}", "jb 2b",
                d = in(reg) dst, a = in(reg) a, n = in(reg) n, i = inout(reg) 0usize => _,
                c = inout(reg) carry, inout("rdx") w => _, out("r9") _, out("r10") _, options(nostack),
            );
        }
    }
    carry
}

#[cfg(not(any(target_arch = "aarch64", all(target_arch = "x86_64", target_feature = "bmi2", target_feature = "adx"))))]
#[inline]
unsafe fn addmul_1_raw(dst: *mut u64, a: *const u64, n: usize, w: u64) -> u64 {
    let mut c = 0u64;
    for i in 0..n {
        let p = u128::from(unsafe { *a.add(i) }) * u128::from(w) + u128::from(unsafe { *dst.add(i) }) + u128::from(c);
        unsafe { dst.add(i).write(p as u64) }; c = (p >> 64) as u64;
    }
    c
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn submul_1_raw(mut dst: *mut u64, mut a: *const u64, n: usize, w: u64) -> u64 {
    let mut borrow: u64 = 0;
    let blocks = n >> 2;
    let mut left = n & 3;
    unsafe {
        if blocks != 0 {
            core::arch::asm!(
                "2:",
                "ldp x8, x9, [{ap}]", "ldp x10, x11, [{ap}, #16]", "add {ap}, {ap}, #32",
                "mul x12, x8, {w}", "umulh x8, x8, {w}", "mul x13, x9, {w}", "umulh x9, x9, {w}",
                "mul x14, x10, {w}", "umulh x10, x10, {w}", "mul x15, x11, {w}", "umulh x11, x11, {w}",
                "adds x12, x12, {b}", "adcs x13, x13, x8", "adcs x14, x14, x9", "adcs x15, x15, x10", "adc {b}, x11, xzr",
                "ldp x8, x9, [{dp}]", "ldp x10, x11, [{dp}, #16]",
                "subs x8, x8, x12", "sbcs x9, x9, x13", "sbcs x10, x10, x14", "sbcs x11, x11, x15", "cinc {b}, {b}, lo",
                "stp x8, x9, [{dp}]", "stp x10, x11, [{dp}, #16]", "add {dp}, {dp}, #32",
                "sub {blk}, {blk}, #1", "cbnz {blk}, 2b",
                dp = inout(reg) dst, ap = inout(reg) a, w = in(reg) w,
                blk = inout(reg) blocks => _, b = inout(reg) borrow,
                out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                out("x12") _, out("x13") _, out("x14") _, out("x15") _, options(nostack),
            );
        }
        while left != 0 {
            let p = u128::from(*a) * u128::from(w) + u128::from(borrow);
            let (d, ov) = (*dst).overflowing_sub(p as u64);
            dst.write(d); borrow = (p >> 64) as u64 + ov as u64;
            a = a.add(1); dst = dst.add(1); left -= 1;
        }
    }
    borrow
}

#[cfg(not(target_arch = "aarch64"))]
#[inline]
unsafe fn submul_1_raw(dst: *mut u64, a: *const u64, n: usize, w: u64) -> u64 {
    let mut b = 0u64;
    for i in 0..n {
        let p = u128::from(unsafe { *a.add(i) }) * u128::from(w) + u128::from(b);
        let (d, ov) = unsafe { (*dst.add(i)).overflowing_sub(p as u64) };
        unsafe { dst.add(i).write(d) }; b = (p >> 64) as u64 + ov as u64;
    }
    b
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn mul_4_raw(dst: *mut u64, a: *const u64, n: usize, w0: u64, w1: u64, w2: u64, w3: u64) -> [u64; 4] {
    let (mut c0, mut c1, mut c2, mut c3) = (0u64, 0u64, 0u64, 0u64);
    unsafe {
        core::arch::asm!(
            "2:", "ldr x8, [{ap}], #8",
            "mul x10, x8, {w0}", "umulh x11, x8, {w0}", "mul x12, x8, {w1}", "umulh x13, x8, {w1}",
            "mul x14, x8, {w2}", "umulh x15, x8, {w2}", "mul x16, x8, {w3}", "umulh x17, x8, {w3}",
            "adds x11, x11, x12", "adcs x13, x13, x14", "adcs x15, x15, x16", "adc x17, x17, xzr",
            "adds x10, x10, {c0}", "str x10, [{dp}], #8",
            "adcs {c0}, x11, {c1}", "adcs {c1}, x13, {c2}", "adcs {c2}, x15, {c3}", "adc {c3}, x17, xzr",
            "sub {left}, {left}, #1", "cbnz {left}, 2b",
            dp = inout(reg) dst => _, ap = inout(reg) a => _, left = inout(reg) n => _,
            w0 = in(reg) w0, w1 = in(reg) w1, w2 = in(reg) w2, w3 = in(reg) w3,
            c0 = inout(reg) c0, c1 = inout(reg) c1, c2 = inout(reg) c2, c3 = inout(reg) c3,
            out("x8") _, out("x10") _, out("x11") _, out("x12") _, out("x13") _,
            out("x14") _, out("x15") _, out("x16") _, out("x17") _, options(nostack),
        );
    }
    [c0, c1, c2, c3]
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn mul_6_raw(dst: *mut u64, a: *const u64, n: usize, w0: u64, w1: u64, w2: u64, w3: u64, w4: u64, w5: u64) -> [u64; 6] {
    let (mut c0, mut c1, mut c2, mut c3, mut c4, mut c5) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    unsafe {
        core::arch::asm!(
            "2:", "ldr x8, [{ap}], #8",
            "mul x9, x8, {w0}", "umulh x10, x8, {w0}", "mul x11, x8, {w1}", "umulh x12, x8, {w1}",
            "mul x13, x8, {w2}", "umulh x14, x8, {w2}", "mul x15, x8, {w3}", "umulh x16, x8, {w3}",
            "mul x17, x8, {w4}", "umulh x22, x8, {w4}", "mul x20, x8, {w5}", "umulh x21, x8, {w5}",
            "adds x10, x10, x11", "adcs x12, x12, x13", "adcs x14, x14, x15",
            "adcs x16, x16, x17", "adcs x22, x22, x20", "adc x21, x21, xzr",
            "adds x9, x9, {c0}", "str x9, [{dp}], #8",
            "adcs {c0}, x10, {c1}", "adcs {c1}, x12, {c2}", "adcs {c2}, x14, {c3}",
            "adcs {c3}, x16, {c4}", "adcs {c4}, x22, {c5}", "adc {c5}, x21, xzr",
            "sub {left}, {left}, #1", "cbnz {left}, 2b",
            dp = inout(reg) dst => _, ap = inout(reg) a => _, left = inout(reg) n => _,
            w0 = in(reg) w0, w1 = in(reg) w1, w2 = in(reg) w2, w3 = in(reg) w3, w4 = in(reg) w4, w5 = in(reg) w5,
            c0 = inout(reg) c0, c1 = inout(reg) c1, c2 = inout(reg) c2, c3 = inout(reg) c3, c4 = inout(reg) c4, c5 = inout(reg) c5,
            out("x8") _, out("x9") _, out("x10") _, out("x11") _, out("x12") _, out("x13") _, out("x14") _,
            out("x15") _, out("x16") _, out("x17") _, out("x20") _, out("x21") _, out("x22") _, options(nostack),
        );
    }
    [c0, c1, c2, c3, c4, c5]
}

#[inline]
fn mul_basecase(dst: &mut [u64], a: &[u64], b: &[u64]) {
    let (n, m) = (a.len(), b.len());
    let (dp, ap) = (dst.as_mut_ptr(), a.as_ptr());
    unsafe {
        #[cfg(target_arch = "aarch64")]
        if m >= 4 && n <= 64 {
            let mut tmp = MaybeUninit::<[u64; 64]>::uninit();
            let tp = tmp.as_mut_ptr().cast::<u64>();
            let mut j = 0usize;
            while j + 4 <= m {
                let first = j == 0;
                let out = if first { dp } else { tp };
                let use6 = m - j >= 6 && m - j != 8;
                if use6 {
                    let c = mul_6_raw(out, ap, n, b[j], b[j+1], b[j+2], b[j+3], b[j+4], b[j+5]);
                    let mut cy = if first { false } else { add_n_raw(dp.add(j), dp.add(j), tp, n) };
                    for (k, ck) in c.into_iter().enumerate() {
                        let (v, ov) = ck.overflowing_add(cy as u64); dp.add(j + n + k).write(v); cy = ov;
                    }
                    j += 6;
                } else {
                    let c = mul_4_raw(out, ap, n, b[j], b[j+1], b[j+2], b[j+3]);
                    let mut cy = if first { false } else { add_n_raw(dp.add(j), dp.add(j), tp, n) };
                    for (k, ck) in c.into_iter().enumerate() {
                        let (v, ov) = ck.overflowing_add(cy as u64); dp.add(j + n + k).write(v); cy = ov;
                    }
                    j += 4;
                }
            }
            while j < m { dp.add(j + n).write(addmul_1_raw(dp.add(j), ap, n, b[j])); j += 1; }
            return;
        }
        dp.add(n).write(mul_1_raw(dp, ap, n, b[0]));
        for j in 1..m { dp.add(j + n).write(addmul_1_raw(dp.add(j), ap, n, b[j])); }
    }
}

// ── Addition, Subtraction, and Signed Helpers ─────────────────────────────────

#[inline]
fn add_slice(dst: &mut [u64], a: &[u64], b: &[u64]) -> usize {
    let (large, small) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let (n, m) = (large.len(), small.len());
    let mut c = unsafe { add_n_raw(dst.as_mut_ptr(), large.as_ptr(), small.as_ptr(), m) };
    for i in m..n {
        if c { (dst[i], c) = large[i].overflowing_add(1); }
        else { dst[i..n].copy_from_slice(&large[i..n]); return n; }
    }
    if c { dst[n] = 1; n + 1 } else { n }
}

#[inline]
fn sub_slice(dst: &mut [u64], large: &[u64], small: &[u64]) -> usize {
    let (n, m) = (large.len(), small.len());
    let mut br = unsafe { sub_n_raw(dst.as_mut_ptr(), large.as_ptr(), small.as_ptr(), m) };
    for i in m..n {
        if br { (dst[i], br) = large[i].overflowing_sub(1); }
        else { dst[i..n].copy_from_slice(&large[i..n]); return trim_len(&dst[..n]); }
    }
    trim_len(&dst[..n])
}

#[inline]
fn add_into(dst: &mut [u64], src: &[u64]) {
    let mut c = unsafe { add_n_raw(dst.as_mut_ptr(), dst.as_ptr(), src.as_ptr(), src.len()) };
    let mut i = src.len();
    while c { (dst[i], c) = dst[i].overflowing_add(1); i += 1; }
}

#[inline]
fn sub_from(dst: &mut [u64], src: &[u64]) {
    let mut br = unsafe { sub_n_raw(dst.as_mut_ptr(), dst.as_ptr(), src.as_ptr(), src.len()) };
    let mut i = src.len();
    while br { (dst[i], br) = dst[i].overflowing_sub(1); i += 1; }
}

#[inline]
fn rsh_in_place(s: &mut [u64], bits: u32) -> usize {
    let mut c = 0u64;
    for w in s.iter_mut().rev() { let next = *w << (64 - bits); *w = (*w >> bits) | c; c = next; }
    trim_len(s)
}

#[inline]
fn signed_add(dst: &mut [u64], dn: &mut usize, dneg: &mut bool, s: &[u64], sneg: bool) {
    let sn = trim_len(s);
    if sn == 0 { return; }
    let s = &s[..sn];
    if *dn == 0 { dst[..sn].copy_from_slice(s); *dn = sn; *dneg = sneg; return; }
    if *dneg == sneg {
        if *dn >= sn {
            let mut c = unsafe { add_n_raw(dst.as_mut_ptr(), dst.as_ptr(), s.as_ptr(), sn) };
            let mut i = sn;
            while c && i < *dn { (dst[i], c) = dst[i].overflowing_add(1); i += 1; }
            if c { dst[*dn] = 1; *dn += 1; }
        } else {
            let mut c = unsafe { add_n_raw(dst.as_mut_ptr(), dst.as_ptr(), s.as_ptr(), *dn) };
            for i in *dn..sn { (dst[i], c) = s[i].overflowing_add(c as u64); }
            *dn = sn;
            if c { dst[*dn] = 1; *dn += 1; }
        }
        return;
    }
    match cmp_slices(&dst[..*dn], s) {
        Ordering::Equal => { *dn = 0; *dneg = false; }
        Ordering::Greater => { sub_from(&mut dst[..*dn], s); *dn = trim_len(&dst[..*dn]); }
        Ordering::Less => {
            let mut b = unsafe { sub_n_raw(dst.as_mut_ptr(), s.as_ptr(), dst.as_ptr(), *dn) };
            for i in *dn..sn { (dst[i], b) = s[i].overflowing_sub(b as u64); }
            *dn = trim_len(&dst[..sn]); *dneg = sneg;
        }
    }
}

#[inline]
fn divexact_small(x: &mut [u64], d: u64, inv: u64) -> usize {
    let mut b = 0u64;
    for v in x.iter_mut() {
        let (diff, b1) = v.overflowing_sub(b);
        let q = diff.wrapping_mul(inv);
        *v = q;
        b = ((u128::from(q) * u128::from(d)) >> 64) as u64 + b1 as u64;
    }
    trim_len(x)
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn sum(a: i64, b: i64, subtract: bool) -> i64 {
    let (mut x, mut y) = (0, 0);
    let mut left = unsafe { Operand::read(a, &mut x) };
    let mut right = unsafe { Operand::read(b, &mut y) };
    right.neg ^= subtract;
    if left.d.len() < right.d.len() { core::mem::swap(&mut left, &mut right); }
    let (n, m) = (left.d.len(), right.d.len());
    if m == 0 { return fresh(left.neg, left.d); }
    reach(n + 1);
    if n == 1 {
        let (u, v) = (left.d[0], right.d[0]);
        return if left.neg == right.neg { wide(left.neg, u as u128 + v as u128) }
        else { single(left.neg ^ (u < v), u.abs_diff(v)) };
    }
    if left.neg == right.neg {
        let made = Made::new(n + 1);
        let p = made.digits();
        unsafe { return made.finish(left.neg, add_slice(slice::from_raw_parts_mut(p, n + 1), left.d, right.d)); }
    }
    match left.cmp_abs(right) {
        Ordering::Equal => return ZERO,
        Ordering::Less => core::mem::swap(&mut left, &mut right),
        Ordering::Greater => {}
    }
    let made = Made::new(n);
    let p = made.digits();
    unsafe { made.finish(left.neg, sub_slice(slice::from_raw_parts_mut(p, n), left.d, right.d)) }
}

// ── Subtractive Karatsuba and Bodrato Toom-3 ───────────────────────────

fn mul_scratch(a_len: usize, b_len: usize) -> usize {
    let (n, m) = (a_len.max(b_len), a_len.min(b_len));
    if m < KARATSUBA_THRESHOLD { return 0; }
    if n >= 2 * m { return 2 * m + mul_scratch(m, m); }
    let k3 = n.div_ceil(3);
    if m >= TOOM3_THRESHOLD && m > 2 * k3 {
        let (p, v) = (k3 + 1, 2 * (k3 + 1) + 1);
        return 6 * p + 3 * v + mul_scratch(p, p);
    }
    let h = n - n / 2;
    4 * h + 1 + mul_scratch(h, h)
}

fn eval3(x0: &[u64], x1: &[u64], x2: &[u64], p1: &mut [u64], pm1: &mut [u64], pm2: &mut [u64], tmp: &mut [u64]) -> (usize, usize, bool, usize, bool) {
    let tn = add_slice(tmp, x0, x2);
    let n1 = add_slice(p1, &tmp[..tn], x1);
    let (nm1, sm1) = match cmp_slices(&tmp[..tn], x1) {
        Ordering::Less => (sub_slice(pm1, x1, &tmp[..tn]), true),
        Ordering::Equal => (0, false),
        Ordering::Greater => (sub_slice(pm1, &tmp[..tn], x1), false),
    };
    let (mut s_len, mut s_neg) = (nm1, sm1);
    pm2[..nm1].copy_from_slice(&pm1[..nm1]);
    signed_add(pm2, &mut s_len, &mut s_neg, x2, false);
    let mut c = 0u64;
    for d in &mut pm2[..s_len] { let next = *d >> 63; *d = (*d << 1) | c; c = next; }
    if c != 0 { pm2[s_len] = c; s_len += 1; }
    signed_add(pm2, &mut s_len, &mut s_neg, x0, true);
    (n1, nm1, sm1, s_len, s_neg)
}

fn mul_toom3(dst: &mut [u64], a: &[u64], b: &[u64], scratch: &mut [u64]) {
    let (n, m) = (a.len(), b.len());
    let k = n.div_ceil(3);
    let (p, v) = (k + 1, 2 * (k + 1) + 1);
    let (pa1, rest) = scratch.split_at_mut(p);
    let (pam1, rest) = rest.split_at_mut(p);
    let (pam2, rest) = rest.split_at_mut(p);
    let (pb1, rest) = rest.split_at_mut(p);
    let (pbm1, rest) = rest.split_at_mut(p);
    let (pbm2, rest) = rest.split_at_mut(p);
    let (w1, rest) = rest.split_at_mut(v);
    let (w2, rest) = rest.split_at_mut(v);
    let (w3, rest) = rest.split_at_mut(v);
    let (a0, a1, a2) = (&a[..k], &a[k..2 * k], &a[2 * k..]);
    let (b0, b1, b2) = (&b[..k], &b[k..2 * k], &b[2 * k..]);
    let (na1, nam1, sam1, nam2, sam2) = eval3(a0, a1, a2, pa1, pam1, pam2, w1);
    let (nb1, nbm1, sbm1, nbm2, sbm2) = eval3(b0, b1, b2, pb1, pbm1, pbm2, w1);
    let dm = |out: &mut [u64], x: &[u64], y: &[u64], sc: &mut [u64]| -> usize {
        if x.is_empty() || y.is_empty() { 0 } else { mul_rec(&mut out[..x.len() + y.len()], x, y, sc); trim_len(&out[..x.len() + y.len()]) }
    };
    let mut w1_len = dm(w1, &pa1[..na1], &pb1[..nb1], rest);
    let mut w2_len = dm(w2, &pam1[..nam1], &pbm1[..nbm1], rest);
    let mut w2_neg = sam1 != sbm1 && w2_len != 0;
    let mut w3_len = dm(w3, &pam2[..nam2], &pbm2[..nbm2], rest);
    let mut w3_neg = sam2 != sbm2 && w3_len != 0;
    let (v0_slot, tail) = dst[..n + m].split_at_mut(2 * k);
    let vinf_len = a2.len() + b2.len();
    mul_rec(v0_slot, a0, b0, rest);
    mul_rec(&mut tail[2 * k..2 * k + vinf_len], a2, b2, rest);
    let (v0_n, vinf_n) = (trim_len(v0_slot), trim_len(&tail[2 * k..2 * k + vinf_len]));
    signed_add(w3, &mut w3_len, &mut w3_neg, &w1[..w1_len], true);
    w3_len = divexact_small(&mut w3[..w3_len], 3, INV3);
    w3_neg = w3_neg && w3_len != 0;
    let mut w1_neg = false;
    signed_add(w1, &mut w1_len, &mut w1_neg, &w2[..w2_len], !w2_neg);
    w1_len = rsh_in_place(&mut w1[..w1_len], 1);
    if w1_len == 0 { w1_neg = false; }
    signed_add(w2, &mut w2_len, &mut w2_neg, &v0_slot[..v0_n], true);
    w3_neg = !w3_neg;
    signed_add(w3, &mut w3_len, &mut w3_neg, &w2[..w2_len], w2_neg);
    w3_len = rsh_in_place(&mut w3[..w3_len], 1);
    if w3_len == 0 { w3_neg = false; }
    signed_add(w3, &mut w3_len, &mut w3_neg, &tail[2 * k..2 * k + vinf_n], false);
    signed_add(w3, &mut w3_len, &mut w3_neg, &tail[2 * k..2 * k + vinf_n], false);
    signed_add(w2, &mut w2_len, &mut w2_neg, &w1[..w1_len], w1_neg);
    signed_add(w2, &mut w2_len, &mut w2_neg, &tail[2 * k..2 * k + vinf_n], true);
    signed_add(w1, &mut w1_len, &mut w1_neg, &w3[..w3_len], !w3_neg);
    tail[..2 * k].fill(0);
    if w1_len != 0 { add_into(&mut dst[k..n + m], &w1[..w1_len]); }
    if w2_len != 0 { add_into(&mut dst[2 * k..n + m], &w2[..w2_len]); }
    if w3_len != 0 { add_into(&mut dst[3 * k..n + m], &w3[..w3_len]); }
}

fn mul_rec<'a>(dst: &mut [u64], mut a: &'a [u64], mut b: &'a [u64], scratch: &mut [u64]) {
    if a.len() < b.len() { core::mem::swap(&mut a, &mut b); }
    let (n, m) = (a.len(), b.len());
    if m == 0 { dst[..n].fill(0); return; }
    if m < KARATSUBA_THRESHOLD { mul_basecase(dst, a, b); return; }
    if n >= 2 * m {
        dst[..n + m].fill(0);
        let (tmp, rest) = scratch.split_at_mut(2 * m);
        let mut off = 0;
        while off < n {
            let cl = m.min(n - off);
            mul_rec(&mut tmp[..cl + m], &a[off..off + cl], b, rest);
            add_into(&mut dst[off..n + m], &tmp[..cl + m]);
            off += cl;
        }
        return;
    }
    let k3 = n.div_ceil(3);
    if m >= TOOM3_THRESHOLD && m > 2 * k3 { mul_toom3(dst, a, b, scratch); return; }
    let (k, h) = (n / 2, n - n / 2);
    let ((a_lo, a_hi), (b_lo, b_hi)) = (a.split_at(k), b.split_at(k));
    let (z0, z2) = dst[..n + m].split_at_mut(2 * k);
    let (z1_buf, rest) = scratch.split_at_mut(2 * h);
    let (sum_buf, rest) = rest.split_at_mut(2 * h + 1);
    let (sa, sb) = sum_buf[..2 * h].split_at_mut(h);
    mul_rec(z0, a_lo, b_lo, rest);
    mul_rec(z2, a_hi, b_hi, rest);
    let (sa_len, a_neg) = match cmp_slices(a_lo, a_hi) {
        Ordering::Less => (sub_slice(sa, a_hi, a_lo), true),
        Ordering::Equal => (0, false),
        Ordering::Greater => (sub_slice(sa, a_lo, a_hi), false),
    };
    let (sb_len, b_neg) = match cmp_slices(b_lo, b_hi) {
        Ordering::Less => (sub_slice(sb, b_hi, b_lo), true),
        Ordering::Equal => (0, false),
        Ordering::Greater => (sub_slice(sb, b_lo, b_hi), false),
    };
    let z1_len = if sa_len == 0 || sb_len == 0 { 0 } else {
        mul_rec(&mut z1_buf[..sa_len + sb_len], &sa[..sa_len], &sb[..sb_len], rest);
        trim_len(&z1_buf[..sa_len + sb_len])
    };
    let mut mid_len = add_slice(sum_buf, &z0[..trim_len(z0)], &z2[..trim_len(z2)]);
    if z1_len != 0 {
        if a_neg != b_neg { let mut neg = false; signed_add(sum_buf, &mut mid_len, &mut neg, &z1_buf[..z1_len], false); }
        else { sub_from(&mut sum_buf[..mid_len], &z1_buf[..z1_len]); mid_len = trim_len(&sum_buf[..mid_len]); }
    }
    if mid_len != 0 { add_into(&mut dst[k..n + m], &sum_buf[..mid_len]); }
}

fn mul_slices(dst: &mut [u64], a: &[u64], b: &[u64]) {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let (n, m) = (a.len(), b.len());
    if m == 0 { dst[..n].fill(0); return; }
    if m == 1 { dst[n] = unsafe { mul_1_raw(dst.as_mut_ptr(), a.as_ptr(), n, b[0]) }; return; }
    let need = mul_scratch(n, m);
    if need == 0 { mul_basecase(dst, a, b); } else { with_scratch(need, |buf| mul_rec(dst, a, b, buf)); }
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn mul(a: i64, b: i64) -> i64 {
    if a == ZERO || b == ZERO { return ZERO; }
    let (mut l, mut r) = (0, 0);
    let (mut x, mut y) = (unsafe { Operand::read(a, &mut l) }, unsafe { Operand::read(b, &mut r) });
    if x.d.len() < y.d.len() { core::mem::swap(&mut x, &mut y); }
    let (n, m, neg) = (x.d.len(), y.d.len(), x.neg != y.neg);
    if n == 1 { return wide(neg, u128::from(x.d[0]) * u128::from(y.d[0])); }
    let total = n + m;
    let made = Made::new(total);
    unsafe {
        let dst = slice::from_raw_parts_mut(made.digits(), total);
        mul_slices(dst, x.d, y.d);
        made.finish(neg, total - usize::from(dst[total - 1] == 0))
    }
}

// ── Möller–Granlund Reciprocal + Burnikel–Ziegler D&C Division ───────────────

#[inline(always)]
fn invert_limb_exact(d: u64) -> u64 {
    let d9 = (d >> 55) as usize;
    let d40 = (d >> 24) + 1;
    let v0 = INV_TAB[d9 - 256] as u64;
    let v1 = (v0 << 12) - ((v0 * v0 * d40) >> 38);
    let e1 = (1i64 << 60) - (v1 * d40) as i64;
    let v2 = ((v1 << 13) as i64 + (((v1 as i128) * (e1 as i128)) >> 47) as i64) as u64;
    let e2 = (1i128 << 97) - (u128::from(v2) * u128::from(d)) as i128;
    let mut v = ((u128::from(v2) << 31) as i128 + (((v2 as i128) * e2) >> 66)) as u64;
    let rem = 0u128.wrapping_sub((u128::from(v) * u128::from(d)).wrapping_add(u128::from(d) << 64)).wrapping_sub(1);
    if rem >= u128::from(d) { v = v.wrapping_add(1); }
    v
}

#[inline(always)]
fn udiv_qrnnd_preinv(nh: u64, nl: u64, d: u64, inv: u64) -> (u64, u64) {
    let q = u128::from(nh) * u128::from(inv) + ((u128::from(nh) << 64) | u128::from(nl));
    let (mut q1, q0) = (((q >> 64) as u64).wrapping_add(1), q as u64);
    let mut r = nl.wrapping_sub(q1.wrapping_mul(d));
    if r > q0 { q1 = q1.wrapping_sub(1); r = r.wrapping_add(d); }
    if r >= d { q1 = q1.wrapping_add(1); r = r.wrapping_sub(d); }
    (q1, r)
}

#[inline]
fn invert_2x1(d1: u64, d0: u64) -> u64 {
    let mut v = invert_limb_exact(d1);
    let mut p = d1.wrapping_mul(v).wrapping_add(d0);
    if p < d0 {
        v = v.wrapping_sub(1);
        if p >= d1 { v = v.wrapping_sub(1); p = p.wrapping_sub(d1); }
        p = p.wrapping_sub(d1);
    }
    let t = u128::from(v) * u128::from(d0);
    let (t1, t0) = ((t >> 64) as u64, t as u64);
    p = p.wrapping_add(t1);
    if p < t1 {
        v = v.wrapping_sub(1);
        if ((u128::from(p) << 64) | u128::from(t0)) >= ((u128::from(d1) << 64) | u128::from(d0)) { v = v.wrapping_sub(1); }
    }
    v
}

#[inline(always)]
fn udiv_qr_3by2_preinv(n2: u64, n1: u64, n0: u64, d1: u64, d0: u64, inv: u64) -> (u64, u64, u64) {
    let d = (u128::from(d1) << 64) | u128::from(d0);
    let qp = u128::from(n2) * u128::from(inv) + ((u128::from(n2) << 64) | u128::from(n1));
    let (mut q1, q0) = ((qp >> 64) as u64, qp as u64);
    let r_hi = n1.wrapping_sub(q1.wrapping_mul(d1));
    let mut rem = ((u128::from(r_hi) << 64) | u128::from(n0)).wrapping_sub(u128::from(q1) * u128::from(d0)).wrapping_sub(d);
    q1 = q1.wrapping_add(1);
    if ((rem >> 64) as u64) >= q0 { q1 = q1.wrapping_sub(1); rem = rem.wrapping_add(d); }
    if rem >= d { q1 = q1.wrapping_add(1); rem = rem.wrapping_sub(d); }
    (q1, (rem >> 64) as u64, rem as u64)
}

#[inline]
fn knuth_step(u: &mut [u64], i: usize, v: &[u64], d1: u64, d0: u64, inv: u64) -> u64 {
    let m = v.len();
    let (n2, n1, n0) = (u[i + m], u[i + m - 1], u[i + m - 2]);
    let mut qhat = if n2 == d1 && n1 == d0 { u64::MAX } else { udiv_qr_3by2_preinv(n2, n1, n0, d1, d0, inv).0 };
    let borrow = unsafe { submul_1_raw(u.as_mut_ptr().add(i), v.as_ptr(), m, qhat) };
    let (top, under) = u[i + m].overflowing_sub(borrow);
    u[i + m] = top;
    if under {
        qhat -= 1;
        let c = unsafe { add_n_raw(u.as_mut_ptr().add(i), u.as_ptr().add(i), v.as_ptr(), m) };
        u[i + m] = u[i + m].wrapping_add(c as u64);
    }
    qhat
}

#[cold]
fn knuth_s4_edge(u: &mut [u64], i: usize, v: [u64; 4]) -> u64 {
    let (mut qhat, mut b) = (u64::MAX, 0u64);
    for (k, vk) in v.into_iter().enumerate() {
        let p = u128::from(vk) * u128::from(qhat) + u128::from(b);
        let (d, ov) = u[i + k].overflowing_sub(p as u64);
        u[i + k] = d; b = (p >> 64) as u64 + ov as u64;
    }
    let (top, under) = u[i + 4].overflowing_sub(b);
    u[i + 4] = top;
    if under {
        qhat -= 1;
        let mut c = false;
        for (k, vk) in v.into_iter().enumerate() { (u[i + k], c) = u[i + k].carrying_add(vk, c); }
        u[i + 4] = u[i + 4].wrapping_add(c as u64);
    }
    qhat
}

#[inline]
fn knuth_norm_s4(q_out: &mut [u64], u: &mut [u64], n: usize, v: [u64; 4]) {
    let inv = invert_2x1(v[3], v[2]);
    for i in (0..=n - 4).rev() {
        let (n2, n1, n0) = (u[i + 4], u[i + 3], u[i + 2]);
        if n2 == v[3] && n1 == v[2] {
            let qhat = knuth_s4_edge(u, i, v);
            if !q_out.is_empty() { q_out[i] = qhat; }
            continue;
        }
        let (mut q, r1, r0) = udiv_qr_3by2_preinv(n2, n1, n0, v[3], v[2], inv);
        let q128 = u128::from(q);
        let p0 = u128::from(v[0]) * q128;
        let (d0_v, ov0) = u[i].overflowing_sub(p0 as u64);
        u[i] = d0_v;
        let p1 = u128::from(v[1]) * q128 + u128::from((p0 >> 64) as u64 + ov0 as u64);
        let (d1_v, ov1) = u[i + 1].overflowing_sub(p1 as u64);
        u[i + 1] = d1_v;
        let (nr0, c0) = r0.overflowing_sub((p1 >> 64) as u64 + ov1 as u64);
        let (nr1, c1) = r1.overflowing_sub(c0 as u64);
        u[i + 2] = nr0; u[i + 3] = nr1;
        if c1 {
            q -= 1;
            let mut c = false;
            for (k, vk) in v.into_iter().enumerate() { (u[i + k], c) = u[i + k].carrying_add(vk, c); }
        }
        u[i + 4] = 0;
        if !q_out.is_empty() { q_out[i] = q; }
    }
}

fn knuth_norm(q_out: &mut [u64], r_out: &mut [u64], u_in: &[u64], v: &[u64], u: &mut [u64]) {
    let (n, m) = (u_in.len(), v.len());
    u[..n].copy_from_slice(u_in); u[n] = 0;
    let (d1, d0) = (v[m - 1], v[m - 2]);
    let inv = invert_2x1(d1, d0);
    for i in (0..=n - m).rev() {
        let qhat = knuth_step(u, i, v, d1, d0, inv);
        if i < q_out.len() { q_out[i] = qhat; }
    }
    if !r_out.is_empty() { r_out[..m].copy_from_slice(&u[..m]); }
}

fn bz_scratch(n: usize) -> usize {
    if n < BZ_DIV_LIMIT || (n & 1) != 0 { return 2 * n + 1; }
    let h = n / 2;
    8 * h + 1 + bz_scratch(h).max(mul_scratch(h, h))
}

fn bz_div_2n_1n(q: &mut [u64], r: &mut [u64], a: &[u64], b: &[u64], scratch: &mut [u64]) {
    let n = b.len();
    if n < BZ_DIV_LIMIT || (n & 1) != 0 { knuth_norm(q, r, a, b, scratch); return; }
    let h = n / 2;
    let (c1, rest) = scratch.split_at_mut(n);
    bz_div_3n_2n(&mut q[h..n], c1, &a[h..4 * h], b, rest);
    let (t, rest) = rest.split_at_mut(3 * h);
    t[..h].copy_from_slice(&a[..h]); t[h..3 * h].copy_from_slice(c1);
    bz_div_3n_2n(&mut q[..h], r, t, b, rest);
}

fn bz_div_3n_2n(q: &mut [u64], r: &mut [u64], a: &[u64], b: &[u64], scratch: &mut [u64]) {
    let h = q.len();
    let (a3, a2, a1) = (&a[..h], &a[h..2 * h], &a[2 * h..3 * h]);
    let (b2, b1) = (&b[..h], &b[h..2 * h]);
    let (c_buf, rest) = scratch.split_at_mut(h + 1);
    let (d, rest) = rest.split_at_mut(2 * h);
    let c_top = if cmp_slices(a1, b1) == Ordering::Less {
        bz_div_2n_1n(q, &mut c_buf[..h], &a[h..3 * h], b1, rest); 0u64
    } else {
        q.fill(u64::MAX);
        unsafe { add_n_raw(c_buf.as_mut_ptr(), a2.as_ptr(), b1.as_ptr(), h) as u64 }
    };
    if mul_scratch(h, h) == 0 { mul_basecase(d, q, b2); } else { mul_rec(d, q, b2, rest); }
    r[..h].copy_from_slice(a3); r[h..2 * h].copy_from_slice(&c_buf[..h]);
    let borrow = unsafe { sub_n_raw(r.as_mut_ptr(), r.as_ptr(), d.as_ptr(), 2 * h) };
    let mut r_top = (c_top as i64) - (borrow as i64);
    while r_top < 0 {
        let mut b1 = true;
        for w in q.iter_mut() { (*w, b1) = w.overflowing_sub(b1 as u64); if !b1 { break; } }
        r_top += unsafe { add_n_raw(r.as_mut_ptr(), r.as_ptr(), b.as_ptr(), 2 * h) } as i64;
    }
}

fn div_rem_slices(q_out: &mut [u64], r_out: &mut [u64], a: &[u64], b: &[u64]) {
    let (n, s) = (a.len(), b.len());
    let shift = b[s - 1].leading_zeros();
    if s < BZ_DIV_LIMIT {
        with_scratch_small(n + 1 + if shift == 0 { 0 } else { s }, |block| {
            let (u, v_buf) = block.split_at_mut(n + 1);
            let v: &[u64] = if shift == 0 {
                u[..n].copy_from_slice(a); u[n] = 0; b
            } else {
                let _ = unsafe { shift_left(v_buf.as_mut_ptr(), b, shift) };
                u[n] = unsafe { shift_left(u.as_mut_ptr(), a, shift) };
                v_buf
            };
            if s == 4 {
                knuth_norm_s4(q_out, u, n, [v[0], v[1], v[2], v[3]]);
            } else {
                let (d1, d0) = (v[s - 1], v[s - 2]);
                let inv = invert_2x1(d1, d0);
                for i in (0..=n - s).rev() {
                    let qhat = knuth_step(u, i, v, d1, d0, inv);
                    if !q_out.is_empty() { q_out[i] = qhat; }
                }
            }
            if !r_out.is_empty() {
                if shift == 0 { r_out[..s].copy_from_slice(&u[..s]); }
                else { let _ = unsafe { shift_right(r_out.as_mut_ptr(), &u[..s], shift) }; }
            }
        });
        return;
    }
    let m_pow = s.div_ceil(BZ_DIV_LIMIT).next_power_of_two();
    let m_len = s.div_ceil(m_pow) * m_pow;
    let pad = m_len - s;
    let a_raw = n + pad + usize::from(shift != 0);
    let total_a = a_raw.div_ceil(m_len).max(2) * m_len;
    with_scratch(total_a + 5 * m_len + bz_scratch(m_len), |buf| {
        let (bp, buf) = buf.split_at_mut(m_len);
        let (ap, buf) = buf.split_at_mut(total_a);
        let (rem, buf) = buf.split_at_mut(m_len);
        let (qt, scratch) = buf.split_at_mut(m_len);
        bp[..pad].fill(0); ap[..pad].fill(0); ap[a_raw..].fill(0);
        if shift == 0 { bp[pad..m_len].copy_from_slice(b); ap[pad..pad + n].copy_from_slice(a); }
        else {
            let _ = unsafe { shift_left(bp.as_mut_ptr().add(pad), b, shift) };
            ap[pad + n] = unsafe { shift_left(ap.as_mut_ptr().add(pad), a, shift) };
        }
        if !q_out.is_empty() { q_out.fill(0); }
        let mut ci = a_raw.div_ceil(m_len).saturating_sub(1);
        let rem_start = ci * m_len;
        let rem_len = a_raw - rem_start;
        if rem_start >= m_len && a_raw == rem_start + 1 && ap[rem_start] < bp[m_len - 1] {
            rem.copy_from_slice(&ap[rem_start - m_len..rem_start]);
            let mut hi = ap[rem_start];
            let (d1, d0) = (bp[m_len - 1], bp[m_len - 2]);
            let inv = invert_2x1(d1, d0);
            let mut qhat = if hi == d1 && rem[m_len - 1] == d0 { u64::MAX }
            else { udiv_qr_3by2_preinv(hi, rem[m_len - 1], rem[m_len - 2], d1, d0, inv).0 };
            let borrow = unsafe { submul_1_raw(rem.as_mut_ptr(), bp.as_ptr(), m_len, qhat) };
            let (top, under) = hi.overflowing_sub(borrow); hi = top;
            if under {
                qhat -= 1;
                hi = hi.wrapping_add(unsafe { add_n_raw(rem.as_mut_ptr(), rem.as_ptr(), bp.as_ptr(), m_len) } as u64);
            }
            let _ = hi;
            if !q_out.is_empty() && rem_start - m_len < q_out.len() { q_out[rem_start - m_len] = qhat; }
            ci -= 1;
        } else if rem_len <= m_len && cmp_slices(&ap[rem_start..a_raw], bp) == Ordering::Less {
            rem[..rem_len].copy_from_slice(&ap[rem_start..a_raw]); rem[rem_len..m_len].fill(0);
        } else {
            rem[..rem_len].copy_from_slice(&ap[rem_start..a_raw]); rem[rem_len..m_len].fill(0);
            let mut q_hi = 0u64;
            while cmp_slices(rem, bp) != Ordering::Less {
                let _ = unsafe { sub_n_raw(rem.as_mut_ptr(), rem.as_ptr(), bp.as_ptr(), m_len) };
                q_hi += 1;
            }
            if q_hi != 0 && !q_out.is_empty() && rem_start < q_out.len() { q_out[rem_start] = q_hi; }
        }
        let (pair, bz_rest) = scratch.split_at_mut(2 * m_len);
        while ci > 0 {
            ci -= 1;
            pair[..m_len].copy_from_slice(&ap[ci * m_len..(ci + 1) * m_len]);
            pair[m_len..2 * m_len].copy_from_slice(rem);
            bz_div_2n_1n(qt, rem, pair, bp, bz_rest);
            if !q_out.is_empty() && ci * m_len < q_out.len() {
                let take = m_len.min(q_out.len() - ci * m_len);
                q_out[ci * m_len..ci * m_len + take].copy_from_slice(&qt[..take]);
            }
        }
        if !r_out.is_empty() {
            if shift == 0 { r_out[..s].copy_from_slice(&rem[pad..m_len]); }
            else { let _ = unsafe { shift_right(r_out.as_mut_ptr(), &rem[pad..m_len], shift) }; }
        }
    });
}

#[inline(never)]
#[cold]
fn divide_big<const REM: bool>(x: Operand<'_>, y: Operand<'_>) -> i64 {
    let neg = !REM && x.neg != y.neg;
    let (n, m) = (x.d.len(), y.d.len());
    let q_room = n - m + 1;
    let room = if REM { m } else { q_room + usize::from(x.neg) };
    let made = Made::new(room);
    let p = made.digits();
    unsafe {
        if !REM { p.write_bytes(0, room); }
        if REM {
            let r_s = slice::from_raw_parts_mut(p, m);
            div_rem_slices(&mut [], r_s, x.d, y.d);
            if x.neg && r_s.iter().any(|&w| w != 0) { let _ = sub_n_raw(r_s.as_mut_ptr(), y.d.as_ptr(), r_s.as_ptr(), m); }
        } else {
            with_scratch_small(m, |r_s| {
                div_rem_slices(slice::from_raw_parts_mut(p, q_room), r_s, x.d, y.d);
                if x.neg && r_s.iter().any(|&w| w != 0) { increment(p, room); }
            });
        }
        made.finish(neg, trim(p, room))
    }
}

#[inline]
unsafe fn euclidean_single<const REM: bool>(x: Operand<'_>, divisor: u64, neg: bool) -> i64 {
    let u = x.d;
    if let [u0] = u {
        let rem = u0 % divisor;
        let adjust = x.neg && rem != 0;
        return if REM { single(false, if adjust { divisor - rem } else { rem }) }
        else { single(neg, u0 / divisor + adjust as u64) };
    }
    let shift = divisor.leading_zeros();
    let d = divisor << shift;
    let inv = invert_limb_exact(d);
    let mut rem = if shift == 0 { 0 } else { u[u.len() - 1] >> (64 - shift) };
    let made = if REM { None } else { Some(Made::new(u.len())) };
    for i in (0..u.len()).rev() {
        let lo = if shift == 0 { u[i] } else { (u[i] << shift) | if i > 0 { u[i - 1] >> (64 - shift) } else { 0 } };
        let (q, r) = udiv_qrnnd_preinv(rem, lo, d, inv);
        rem = r;
        if let Some(ref m) = made { unsafe { m.digits().add(i).write(q) }; }
    }
    let r = rem >> shift;
    let adjust = x.neg && r != 0;
    if REM { return single(false, if adjust { divisor - r } else { r }); }
    let m = made.unwrap();
    let p = m.digits();
    if adjust { unsafe { increment(p, u.len()) }; }
    unsafe { m.finish(neg, trim(p, u.len())) }
}

#[inline]
fn top_quotient(u: &[u64], v: &[u64]) -> Option<u64> {
    let n = u.len();
    let shift = 65 - u[n - 1].leading_zeros();
    let top = |h: u64, l: u64| (((u128::from(h) << 64) | u128::from(l)) >> shift) as u64;
    let (a, b) = (top(u[n - 1], u[n - 2]), top(v.get(n - 1).copied().unwrap_or(0), v[n - 2]));
    let q = a.checked_div(b)?;
    (q == a / (b + 1)).then_some(q)
}

unsafe fn euclidean<const REM: bool>(a: i64, b: i64) -> i64 {
    if a == ZERO { return ZERO; }
    let (mut l, mut r) = (0, 0);
    let (x, y) = (unsafe { Operand::read(a, &mut l) }, unsafe { Operand::read(b, &mut r) });
    let (u, v) = (x.d, y.d);
    let (n, m, neg) = (u.len(), v.len(), x.neg != y.neg);
    if n < m {
        if REM { return if x.neg { unsafe { sum(a, b, y.neg) } } else { fresh(false, u) }; }
        return if !x.neg { ZERO } else if y.neg { ONE } else { NEG_ONE };
    }
    reach(if REM { m + 1 } else { n - m + 2 });
    if let [divisor] = v { return unsafe { euclidean_single::<REM>(x, *divisor, neg) }; }
    if n == m && u[n - 1] < v[n - 1] {
        if REM { return if x.neg { unsafe { sum(a, b, y.neg) } } else { fresh(false, u) }; }
        return if !x.neg { ZERO } else if y.neg { ONE } else { NEG_ONE };
    }
    if !REM && n <= m + 1 && let Some(q) = top_quotient(u, v) { return single(neg, q + x.neg as u64); }
    divide_big::<REM>(x, y)
}

pub(crate) unsafe fn quotient(a: i64, b: i64) -> i64 { unsafe { euclidean::<false>(a, b) } }
pub(crate) unsafe fn remainder(a: i64, b: i64) -> i64 { unsafe { euclidean::<true>(a, b) } }

// ── D&C Base-10^19 Decimal Formatting & O(1) exact_dec_len ────────────────────

#[inline]
unsafe fn write_u64_pair(dst: *mut u8, v: u64) {
    unsafe { dst.copy_from_nonoverlapping(DIGITS2.as_ptr().add((v as usize) * 2), 2) };
}

#[inline]
unsafe fn write_19_fixed(dst: *mut u8, mut n: u64) {
    let mut i = 19usize;
    unsafe {
        while i >= 2 { let q = n / 100; i -= 2; write_u64_pair(dst.add(i), n - q * 100); n = q; }
        dst.write(b'0' + n as u8);
    }
}

fn decimal_basecase(d: &[u64], out: &mut [u64]) -> usize {
    let mut n = 1;
    out[0] = 0;
    for &digit in d.iter().rev() {
        let mut carry = digit;
        for chunk in &mut out[..n] {
            let (q, r) = udiv_qrnnd_preinv(*chunk, carry, BASE19, INV_BASE19);
            *chunk = r; carry = q;
        }
        while carry > 0 { let q = carry / BASE19; out[n] = carry - q * BASE19; carry = q; n += 1; }
    }
    n
}

fn pow10_slice<'a>(lvl: usize, cache: &'a [u64], offs: &[usize], lens: &[usize]) -> &'a [u64] {
    match lvl {
        1 => &POW10_19_X2, 2 => &POW10_19_X4, 3 => &POW10_19_X8, 4 => &POW10_19_X16,
        5 => &POW10_19_X32, 6 => &POW10_19_X64, 7 => &POW10_19_X128, 8 => &POW10_19_X256,
        _ => &cache[offs[lvl]..offs[lvl] + lens[lvl]],
    }
}

fn decimal_rec(d: &[u64], out: &mut [u64], lvl: usize, cache: &[u64], offs: &[usize], lens: &[usize]) -> usize {
    let dn = trim_len(d);
    if dn == 0 { out[0] = 0; return 1; }
    let d = &d[..dn];
    if dn <= DEC_DC_THRESHOLD || lvl == 0 { return decimal_basecase(d, out); }
    let pow = pow10_slice(lvl, cache, offs, lens);
    if dn < pow.len() || (dn == pow.len() && cmp_slices(d, pow) == Ordering::Less) {
        return decimal_rec(d, out, lvl - 1, cache, offs, lens);
    }
    let (q_room, r_room, half) = (dn - pow.len() + 1, pow.len(), 1usize << lvl);
    half + with_scratch(q_room + r_room, |buf| {
        let (q, r) = buf.split_at_mut(q_room);
        div_rem_slices(q, r, d, pow);
        let lo_len = decimal_rec(r, &mut out[..half], lvl - 1, cache, offs, lens);
        if lo_len < half { out[lo_len..half].fill(0); }
        decimal_rec(q, &mut out[half..], lvl - 1, cache, offs, lens)
    })
}

pub(crate) unsafe fn decimal<T>(v: i64, consume: impl FnOnce(bool, &[u64]) -> T) -> T {
    let mut scratch = 0;
    let Operand { neg, d } = unsafe { Operand::read(v, &mut scratch) };
    let count = d.len() + d.len() / 16 + 2;
    let mut local = [0u64; 64];
    let (chunks, heap) = if count <= local.len() { (&mut local[..count], false) } else {
        let base = unsafe { memory::allocate(count.checked_mul(8).unwrap()).cast::<u64>() };
        (unsafe { slice::from_raw_parts_mut(base, count) }, true)
    };
    let n = if d.len() <= DEC_DC_THRESHOLD {
        decimal_basecase(d, chunks)
    } else {
        let mut max_lvl = 1usize;
        while (1usize << max_lvl) * 2 <= d.len() && max_lvl < 24 { max_lvl += 1; }
        let (mut offs, mut lens, mut total_cache, mut cur) = ([0usize; 24], [0usize; 24], 0usize, POW10_19_X256.len());
        for lvl in 9..=max_lvl { offs[lvl] = total_cache; cur *= 2; lens[lvl] = cur; total_cache += cur; }
        if total_cache == 0 {
            decimal_rec(d, chunks, max_lvl, &[], &offs, &lens)
        } else {
            with_scratch(total_cache, |cache| {
                for lvl in 9..=max_lvl {
                    let o = offs[lvl];
                    let pl = if lvl == 9 {
                        mul_slices(&mut cache[o..o + 2 * POW10_19_X256.len()], &POW10_19_X256, &POW10_19_X256);
                        2 * POW10_19_X256.len()
                    } else {
                        let (po, pl) = (offs[lvl - 1], lens[lvl - 1]);
                        let (l, r) = cache.split_at_mut(o);
                        mul_slices(&mut r[..2 * pl], &l[po..po + pl], &l[po..po + pl]);
                        2 * pl
                    };
                    lens[lvl] = trim_len(&cache[o..o + pl]);
                }
                decimal_rec(d, chunks, max_lvl, cache, &offs, &lens)
            })
        }
    };
    let result = consume(neg, &chunks[..n]);
    if heap { unsafe { memory::release(chunks.as_mut_ptr().cast()) }; }
    result
}

pub(crate) fn decimal_width(negative: bool, chunks: &[u64]) -> usize {
    let top = chunks.len() - 1;
    19 * top + chunks[top].checked_ilog10().unwrap_or(0) as usize + 1 + usize::from(negative)
}

pub(crate) unsafe fn write_decimal(dst: *mut u8, negative: bool, chunks: &[u64], end: usize) {
    unsafe {
        if negative { dst.write(b'-'); }
        let (mut i, stop) = (end, usize::from(negative));
        for (idx, &chunk) in chunks.iter().enumerate() {
            if idx + 1 < chunks.len() { i -= 19; write_19_fixed(dst.add(i), chunk); }
            else {
                let mut n = chunk;
                while i - stop >= 2 { let q = n / 100; i -= 2; write_u64_pair(dst.add(i), n - q * 100); n = q; }
                if i > stop { i -= 1; dst.add(i).write(b'0' + n as u8); }
            }
        }
    }
}

fn pow10_u64_interval(mut exp: u64) -> (u64, u64, i64) {
    let mul = |(al, ah, ae): (u64, u64, i64), (bl, bh, be): (u64, u64, i64)| {
        let (pl, ph) = (u128::from(al) * u128::from(bl), u128::from(ah) * u128::from(bh));
        let sh = if (pl >> 127) != 0 { 64 } else { 63 };
        let (nl, nh) = ((pl >> sh) as u64, (ph.saturating_add((1u128 << sh) - 1)) >> sh);
        if nh <= u128::from(u64::MAX) { (nl, nh as u64, ae + be + sh as i64) }
        else { (nl >> 1, ((nh + 1) >> 1).min(u128::from(u64::MAX)) as u64, ae + be + sh as i64 + 1) }
    };
    let (mut r, mut b) = ((1u64 << 63, 1u64 << 63, -63i64), (10u64 << 60, 10u64 << 60, -60i64));
    while exp != 0 { if exp & 1 != 0 { r = mul(r, b); } exp >>= 1; if exp != 0 { b = mul(b, b); } }
    r
}

fn exact_dec_len(v: i64) -> usize {
    let mut scratch = 0;
    let Operand { neg, d } = unsafe { Operand::read(v, &mut scratch) };
    let n = d.len();
    if n == 0 { return 1; }
    if n == 1 { return d[0].checked_ilog10().unwrap_or(0) as usize + 1 + usize::from(neg); }
    let lz = d[n - 1].leading_zeros();
    let bits = n * 64 - lz as usize;
    let dl = if lz == 0 { d[n - 1] } else { (d[n - 1] << lz) | (d[n - 2] >> (64 - lz)) };
    let (dh, de) = (dl.saturating_add(1), (bits as i64) - 64);
    let cmp_pow = |exp: u64| -> Option<Ordering> {
        let (pl, ph, pe) = pow10_u64_interval(exp);
        if de > pe {
            return if de - pe >= 2 || dl >= (ph + 1) / 2 { Some(Ordering::Greater) } else { None };
        }
        if de < pe {
            return if pe - de >= 2 || (dh != u64::MAX && (dh >> 1) < pl) { Some(Ordering::Less) } else { None };
        }
        if dl > ph || (dl == ph && dh == u64::MAX) { Some(Ordering::Greater) }
        else if dh < pl { Some(Ordering::Less) } else { None }
    };
    let k = (((bits - 1) as u128 * 0x4d10_4d42_7de7_fbcc) >> 64) as u64;
    for cand in [k, k + 1, k + 2] {
        if cand != 0 && matches!(cmp_pow(cand - 1), Some(Ordering::Greater)) && matches!(cmp_pow(cand), Some(Ordering::Less)) {
            return cand as usize + usize::from(neg);
        }
    }
    unsafe { decimal(v, decimal_width) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_text_bytes_big(v: i64) -> usize {
    if v & 1 == 0 { Decimal::signed(v >> 1).len } else { exact_dec_len(v) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_big(s: *mut Str, at: usize, v: i64) -> usize {
    if v & 1 == 0 { return unsafe { Decimal::signed(v >> 1).at(s, at) }; }
    unsafe {
        decimal(v, |neg, chunks| {
            let len = decimal_width(neg, chunks);
            let end = at.checked_add(len).unwrap();
            assert!(end <= (*s).bytes);
            write_decimal(Str::data(s).cast_mut().add(at), neg, chunks, len);
            end
        })
    }
}

// ── Conversion, Shifts, and Bitwise Ops ───────────────────────────────────────

pub(crate) fn from_double(x: f64) -> i64 {
    let bits = x.to_bits();
    let shift = ((bits >> 52) & 2047) as usize - (1023 + 52);
    let mantissa = (bits & ((1 << 52) - 1)) | (1 << 52);
    bitwise::up(Operand { neg: x.is_sign_negative(), d: slice::from_ref(&mantissa) }, shift / 64, (shift % 64) as u32)
}

unsafe fn append(p: *mut u64, n: &mut usize, scale: u64, chunk: u64) {
    if *n == 0 { if chunk != 0 { unsafe { p.write(chunk) }; *n = 1; } return; }
    let carry = unsafe { mul_1_raw(p, p, *n, scale) };
    let (v, mut c) = unsafe { (*p).overflowing_add(chunk) };
    unsafe { p.write(v) };
    let mut i = 1;
    while c && i < *n { let (nv, nx) = unsafe { (*p.add(i)).overflowing_add(1) }; unsafe { p.add(i).write(nv) }; c = nx; i += 1; }
    let top = carry + c as u64;
    if top != 0 { unsafe { p.add(*n).write(top) }; *n += 1; }
}

pub(crate) fn from_digits(neg: bool, base: u8, digits: &[u8]) -> i64 {
    let bits = if base == 10 { 4 } else { base.trailing_zeros() as usize };
    let room = if base == 10 { digits.len().div_ceil(19) + 1 } else { digits.len().div_ceil(64) * bits };
    let made = Made::new(room);
    let (p, mut n) = (made.digits(), 0);
    if base == 10 {
        let (mut chunk, mut scale) = (0u64, 1u64);
        for &c in digits {
            if c == b'_' { continue; }
            chunk = chunk * 10 + (c - b'0') as u64; scale *= 10;
            if scale == BASE19 { unsafe { append(p, &mut n, scale, chunk) }; scale = 1; chunk = 0; }
        }
        if scale != 1 { unsafe { append(p, &mut n, scale, chunk) }; }
    } else {
        let (mut chunk, mut shift) = (0u64, 0);
        for &c in digits.iter().rev() {
            if c == b'_' { continue; }
            let val = if c <= b'9' { c - b'0' } else { (c | 32) - b'a' + 10 } as u64;
            chunk |= val << shift; shift += bits;
            if shift >= 64 { unsafe { p.add(n).write(chunk) }; n += 1; shift -= 64; chunk = val >> (bits - shift); }
        }
        if shift != 0 { unsafe { p.add(n).write(chunk) }; n += 1; }
        n = unsafe { trim(p, n) };
    }
    unsafe { made.finish(neg, n) }
}

pub(crate) unsafe fn shift_left(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    let mut c = 0;
    for (i, &l) in d.iter().enumerate() { unsafe { p.add(i).write((l << bits) | c) }; c = l >> (64 - bits); }
    c
}

pub(crate) unsafe fn shift_right(p: *mut u64, d: &[u64], bits: u32) -> u64 {
    let mut c = 0;
    for (i, &l) in d.iter().enumerate().rev() { unsafe { p.add(i).write((l >> bits) | c) }; c = l << (64 - bits); }
    c
}

pub(crate) unsafe fn increment(p: *mut u64, n: usize) -> u64 {
    for i in 0..n {
        let d = unsafe { p.add(i) };
        let s = unsafe { d.read() }.wrapping_add(1);
        unsafe { d.write(s) };
        if s != 0 { return 0; }
    }
    1
}

struct Complement { mask: u64, carry: bool }
impl Complement {
    fn new(neg: bool) -> Self { Self { mask: 0u64.wrapping_sub(neg as u64), carry: neg } }
    fn next(&mut self, d: u64) -> u64 { let (v, c) = (d ^ self.mask).overflowing_add(self.carry as u64); self.carry = c; v }
}

#[inline(never)]
#[cold]
pub(crate) unsafe fn combine(a: i64, b: i64, op: Logic) -> i64 {
    let (mut l, mut r) = (0, 0);
    let (mut x, mut y) = (unsafe { Operand::read(a, &mut l) }, unsafe { Operand::read(b, &mut r) });
    if x.d.len() < y.d.len() { core::mem::swap(&mut x, &mut y); }
    reach(x.d.len() + 1);
    let apply = |u: u64, v: u64| match op { Logic::And => u & v, Logic::Or => u | v, Logic::Xor => u ^ v };
    if !x.neg && !y.neg {
        let n = if matches!(op, Logic::And) { y.d.len() } else { x.d.len() };
        if n == 0 { return ZERO; }
        if n == 1 { return single(false, apply(x.d[0], y.d.first().copied().unwrap_or(0))); }
        let made = Made::new(n);
        let p = made.digits();
        let m = y.d.len();
        for i in 0..m { unsafe { p.add(i).write(apply(x.d[i], y.d[i])) }; }
        if n > m { unsafe { p.add(m).copy_from_nonoverlapping(x.d.as_ptr().add(m), n - m) }; }
        return unsafe { made.finish(false, trim(p, n)) };
    }
    let neg = apply(x.neg as u64, y.neg as u64) != 0;
    let (mut lx, mut ry, mut rs) = (Complement::new(x.neg), Complement::new(y.neg), Complement::new(neg));
    let room = x.d.len() + neg as usize;
    let made = Made::new(room);
    let mut n = 0;
    for i in 0..room {
        let d = rs.next(apply(lx.next(x.d.get(i).copied().unwrap_or(0)), ry.next(y.d.get(i).copied().unwrap_or(0))));
        unsafe { made.digits().add(i).write(d) };
        if d != 0 { n = i + 1; }
    }
    unsafe { made.finish(neg, n) }
}
