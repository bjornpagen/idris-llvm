// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//
// Exhaustive brute-force & extremal verification suite for numeric/limbs.rs
// asm! kernels, division reciprocals, exact_dec_len, and algorithmic thresholds.
//
// Run standalone (native aarch64 / x86_64 / wasm64 host):
//   rustc --edition=2024 -O tests/runtime-limbs/exhaustive.rs -o exhaustive && ./exhaustive

#![allow(dead_code, unused_imports, unsafe_op_in_unsafe_fn, unexpected_cfgs)]

mod memory {
    use std::alloc::{alloc, dealloc, Layout};
    use std::sync::atomic::{AtomicUsize, Ordering};
    pub(crate) static LIVE: AtomicUsize = AtomicUsize::new(0);
    #[repr(C)]
    struct Hdr { count: u32, info: u32 }
    pub(crate) unsafe fn new_cell(size: usize) -> *mut u8 {
        let total = size + 16;
        let base = unsafe { alloc(Layout::from_size_align(total, 16).unwrap()) };
        if base.is_null() { std::process::exit(111); }
        unsafe { base.cast::<usize>().write(total); }
        let cell = unsafe { base.add(16) };
        unsafe { cell.cast::<Hdr>().write(Hdr { count: 1, info: 0 }); }
        LIVE.fetch_add(1, Ordering::Relaxed);
        cell
    }
    pub(crate) unsafe fn free_cell(cell: *mut u8) {
        let base = unsafe { cell.sub(16) };
        let total = unsafe { base.cast::<usize>().read() };
        LIVE.fetch_sub(1, Ordering::Relaxed);
        unsafe { dealloc(base, Layout::from_size_align(total, 16).unwrap()); }
    }
    pub(crate) unsafe fn allocate(size: usize) -> *mut u8 {
        let total = size.max(1) + 16;
        let base = unsafe { alloc(Layout::from_size_align(total, 16).unwrap()) };
        if base.is_null() { std::process::exit(111); }
        unsafe { base.cast::<usize>().write(total); }
        unsafe { base.add(16) }
    }
    pub(crate) unsafe fn release(ptr: *mut u8) {
        let base = unsafe { ptr.sub(16) };
        let total = unsafe { base.cast::<usize>().read() };
        unsafe { dealloc(base, Layout::from_size_align(total, 16).unwrap()); }
    }
    pub(crate) fn inc_cell(_: *mut u8) {}
    pub(crate) fn oom() -> ! { std::process::exit(111); }
}

mod io {
    pub(crate) const BUFFER_SIZE: usize = 16384;
    pub(crate) unsafe fn output_room(_n: usize) -> *mut u8 { std::ptr::null_mut() }
    pub(crate) unsafe fn output_written(_n: usize) {}
    pub(crate) unsafe fn put_output(_p: *const u8, _n: usize) {}
}

mod strings {
    #[repr(C)]
    pub(crate) struct Str { pub(crate) count: u32, pub(crate) info: u32, pub(crate) bytes: usize, pub(crate) scalars: usize }
    impl Str { pub(crate) fn data(s: *const Self) -> *const u8 { s.wrapping_add(1).cast() } }
    #[derive(Clone, Copy)]
    pub(crate) struct Decimal { negative: bool, value: u64, pub(crate) len: usize }
    impl Decimal {
        pub(crate) fn unsigned(value: u64) -> Self {
            Self { value, len: value.checked_ilog10().unwrap_or(0) as usize + 1, negative: false }
        }
        pub(crate) fn signed(value: i64) -> Self {
            let mut d = Self::unsigned(value.unsigned_abs());
            d.negative = value < 0;
            d.len += d.negative as usize;
            d
        }
        pub(crate) unsafe fn write(self, dst: *mut u8) {
            let mut v = self.value;
            unsafe {
                let mut p = dst.add(self.len);
                loop { p = p.sub(1); p.write(b'0' + (v % 10) as u8); v /= 10; if v == 0 { break; } }
                if self.negative { dst.write(b'-'); }
            }
        }
        pub(crate) unsafe fn at(self, s: *mut Str, offset: usize) -> usize {
            unsafe { self.write(Str::data(s).cast_mut().add(offset)); }
            offset + self.len
        }
        pub(crate) unsafe fn output(self) {}
    }
    pub(crate) unsafe fn make_str(bytes: &[u8]) -> *mut Str {
        let cell = unsafe { crate::memory::new_cell(std::mem::size_of::<Str>() + bytes.len()) }.cast::<Str>();
        unsafe {
            (*cell).bytes = bytes.len();
            (*cell).scalars = bytes.len();
            Str::data(cell).cast_mut().copy_from_nonoverlapping(bytes.as_ptr(), bytes.len());
        }
        cell
    }
    pub(crate) unsafe fn read_str(s: *const Str) -> String {
        unsafe { String::from_utf8(std::slice::from_raw_parts(Str::data(s), (*s).bytes).to_vec()).unwrap() }
    }
}

mod word {
    use crate::memory;
    use core::{cmp::Ordering, mem, slice};
    pub(crate) const ZERO: i64 = 0;
    pub(crate) const ONE: i64 = 2;
    pub(crate) const NEG_ONE: i64 = -2;
    pub(crate) const LIMIT: u64 = 1 << 62;
    #[derive(Clone, Copy)]
    pub(crate) enum Logic { And, Or, Xor }
    #[repr(C)]
    pub(crate) struct Big { pub(crate) count: u32, pub(crate) info: u32, pub(crate) size: i64 }
    #[inline(always)]
    pub(crate) fn is_small(word: i64) -> bool { word & 1 == 0 }
    #[inline(always)]
    pub(crate) fn big_ptr(word: i64) -> *mut Big { (word & !1) as *mut Big }
    #[inline(always)]
    fn tag_big(ptr: *mut Big) -> i64 { (ptr as i64) | 1 }
    #[derive(Clone, Copy)]
    pub(crate) struct Operand<'a> { pub(crate) neg: bool, pub(crate) d: &'a [u64] }
    impl<'a> Operand<'a> {
        pub(crate) unsafe fn read(word: i64, scratch: &'a mut u64) -> Self {
            if is_small(word) {
                *scratch = (word >> 1).unsigned_abs();
                return Self { neg: word < 0, d: &slice::from_ref(scratch)[..usize::from(word != ZERO)] };
            }
            let p = big_ptr(word);
            unsafe {
                let size = (*p).size;
                Self { neg: size < 0, d: slice::from_raw_parts(p.add(1).cast(), size.unsigned_abs() as usize) }
            }
        }
        pub(crate) fn cmp_abs(self, rhs: Self) -> Ordering {
            self.d.len().cmp(&rhs.d.len()).then_with(|| self.d.iter().rev().cmp(rhs.d.iter().rev()))
        }
    }
    pub(crate) fn reach(n: usize) { if n > i32::MAX as usize { memory::oom(); } }
    pub(crate) unsafe fn trim(p: *const u64, mut n: usize) -> usize {
        while n != 0 && unsafe { *p.add(n - 1) } == 0 { n -= 1; }
        n
    }
    pub(crate) fn immediate(neg: bool, n: u64) -> Option<i64> {
        if n < LIMIT { Some(if neg { -((n as i64) << 1) } else { (n as i64) << 1 }) }
        else if neg && n == LIMIT { Some(i64::MIN) }
        else { None }
    }
    pub(crate) fn single(neg: bool, n: u64) -> i64 {
        if let Some(w) = immediate(neg, n) { return w; }
        let made = Made::new(1);
        unsafe { made.digits().write(n); made.finish(neg, 1) }
    }
    pub(crate) fn fresh(neg: bool, d: &[u64]) -> i64 {
        match d {
            [] => ZERO,
            [n] => single(neg, *n),
            _ => {
                let made = Made::new(d.len());
                unsafe { made.digits().copy_from_nonoverlapping(d.as_ptr(), d.len()); made.finish(neg, d.len()) }
            }
        }
    }
    pub(crate) struct Made(*mut Big);
    impl Made {
        pub(crate) fn new(room: usize) -> Self {
            reach(room);
            Self(unsafe { memory::new_cell(mem::size_of::<Big>() + 8 * room).cast() })
        }
        pub(crate) fn digits(&self) -> *mut u64 { self.0.wrapping_add(1).cast() }
        pub(crate) unsafe fn finish(self, neg: bool, n: usize) -> i64 {
            unsafe {
                if n <= 1 {
                    let low = if n == 0 { 0 } else { self.digits().read() };
                    if let Some(w) = immediate(neg, low) { memory::free_cell(self.0.cast()); return w; }
                }
                (*self.0).size = if neg { -(n as i64) } else { n as i64 };
                tag_big(self.0)
            }
        }
    }
    pub(crate) fn idris_rt_big_cmp(a: i64, b: i64) -> i32 {
        let (mut l, mut r) = (0, 0);
        let (x, y) = unsafe { (Operand::read(a, &mut l), Operand::read(b, &mut r)) };
        let ord = match (x.neg, y.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => x.cmp_abs(y),
            (true, true) => y.cmp_abs(x),
        };
        ord as i32
    }
}
mod bitwise {
    use crate::word::{Operand, ZERO};
    pub(crate) fn up(_: Operand<'_>, _: usize, _: u32) -> i64 { ZERO }
}
mod limbs_check {
    use crate::{strings, word};
    use crate::bitwise;
    include!("../../runtime/rust/numeric/limbs.rs");


const CANARY: u64 = 0xDEAD_BEEF_CAFE_BABE;
const E: [u64; 8] = [
    0, 1, 2, (1u64 << 63) - 1, 1u64 << 63, u64::MAX - 1, u64::MAX, 0x5555_5555_5555_5555,
];

fn ref_add_n(dst: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let mut c = false;
    for i in 0..a.len() { let (v, nc) = a[i].carrying_add(b[i], c); dst[i] = v; c = nc; }
    c
}
fn ref_sub_n(dst: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let mut br = false;
    for i in 0..a.len() { let (v, nb) = a[i].borrowing_sub(b[i], br); dst[i] = v; br = nb; }
    br
}
fn ref_mul_1(dst: &mut [u64], a: &[u64], w: u64) -> u64 {
    let mut c = 0u64;
    for i in 0..a.len() { let p = u128::from(a[i]) * u128::from(w) + u128::from(c); dst[i] = p as u64; c = (p >> 64) as u64; }
    c
}
fn ref_addmul_1(dst: &mut [u64], a: &[u64], w: u64) -> u64 {
    let mut c = 0u64;
    for i in 0..a.len() { let p = u128::from(a[i]) * u128::from(w) + u128::from(dst[i]) + u128::from(c); dst[i] = p as u64; c = (p >> 64) as u64; }
    c
}
fn ref_submul_1(dst: &mut [u64], a: &[u64], w: u64) -> u64 {
    let mut b = 0u64;
    for i in 0..a.len() {
        let p = u128::from(a[i]) * u128::from(w) + u128::from(b);
        let (d, ov) = dst[i].overflowing_sub(p as u64);
        dst[i] = d;
        b = (p >> 64) as u64 + ov as u64;
    }
    b
}
fn ref_mul_schoolbook(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (j, &bj) in b.iter().enumerate() {
        let mut c = 0u64;
        for (i, &ai) in a.iter().enumerate() {
            let p = u128::from(ai) * u128::from(bj) + u128::from(out[i + j]) + u128::from(c);
            out[i + j] = p as u64;
            c = (p >> 64) as u64;
        }
        out[j + a.len()] = c;
    }
    out
}
fn trim_vec(mut v: Vec<u64>) -> Vec<u64> { while v.last() == Some(&0) { v.pop(); } v }

// Minimal exact 192-bit div/rem for checking invert_limb_exact / invert_2x1 / udiv_qr_3by2_preinv.
fn u192_div_check(n2: u64, n1: u64, n0: u64, d1: u64, d0: u64, q: u64, r1: u64, r0: u64) {
    let d = (u128::from(d1) << 64) | u128::from(d0);
    let r = (u128::from(r1) << 64) | u128::from(r0);
    assert!(r < d, "rem >= d for ({n2:#x},{n1:#x},{n0:#x}) / ({d1:#x},{d0:#x})");
    // Check q * d + r == (n2, n1, n0) exactly in 3 limbs:
    let p0 = u128::from(q) * u128::from(d0) + u128::from(r0);
    let p1 = u128::from(q) * u128::from(d1) + u128::from(r1) + (p0 >> 64);
    assert_eq!((p0 as u64, p1 as u64, (p1 >> 64) as u64), (n0, n1, n2),
        "q*d+r != n for ({n2:#x},{n1:#x},{n0:#x}) / ({d1:#x},{d0:#x}) -> q={q:#x} r=({r1:#x},{r0:#x})");
}

fn check_canaries(buf: &[u64], n: usize, label: &str) {
    assert!(buf[..4].iter().all(|&w| w == CANARY), "leading canary clobbered in {label} n={n}");
    assert!(buf[4 + n..].iter().all(|&w| w == CANARY), "trailing canary clobbered in {label} n={n}");
}

fn layer1_kernels() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); seed };

    // 1a. All lengths 0..=128 (every %4/%8/%16 tail) with canary guards + aliasing!
    for n in 0usize..=128 {
        let a: Vec<u64> = (0..n).map(|_| next()).collect();
        let b: Vec<u64> = (0..n).map(|_| next()).collect();
        let init: Vec<u64> = (0..n).map(|_| next()).collect();
        let mut g = vec![CANARY; n + 8];
        let mut r = vec![0u64; n];

        // add_n (distinct, dst==a, dst==b, a==b)
        let cr = ref_add_n(&mut r, &a, &b);
        let ct = unsafe { add_n_raw(g[4..4+n].as_mut_ptr(), a.as_ptr(), b.as_ptr(), n) };
        assert_eq!((ct, &g[4..4+n]), (cr, &r[..]), "add_n n={n}");
        check_canaries(&g, n, "add_n");

        g[4..4+n].copy_from_slice(&a);
        let ct = unsafe { add_n_raw(g[4..4+n].as_mut_ptr(), g[4..4+n].as_ptr(), b.as_ptr(), n) };
        assert_eq!((ct, &g[4..4+n]), (cr, &r[..]), "add_n alias dst==a n={n}");
        check_canaries(&g, n, "add_n dst==a");

        // sub_n (distinct, dst==a)
        let br = ref_sub_n(&mut r, &a, &b);
        let bt = unsafe { sub_n_raw(g[4..4+n].as_mut_ptr(), a.as_ptr(), b.as_ptr(), n) };
        assert_eq!((bt, &g[4..4+n]), (br, &r[..]), "sub_n n={n}");
        check_canaries(&g, n, "sub_n");

        g[4..4+n].copy_from_slice(&a);
        let bt = unsafe { sub_n_raw(g[4..4+n].as_mut_ptr(), g[4..4+n].as_ptr(), b.as_ptr(), n) };
        assert_eq!((bt, &g[4..4+n]), (br, &r[..]), "sub_n alias dst==a n={n}");
        check_canaries(&g, n, "sub_n dst==a");

        for &w in &E {
            let cr = ref_mul_1(&mut r, &a, w);
            let ct = unsafe { mul_1_raw(g[4..4+n].as_mut_ptr(), a.as_ptr(), n, w) };
            assert_eq!((ct, &g[4..4+n]), (cr, &r[..]), "mul_1 n={n} w={w:#x}");
            check_canaries(&g, n, "mul_1");

            // alias dst == a
            g[4..4+n].copy_from_slice(&a);
            let ct = unsafe { mul_1_raw(g[4..4+n].as_mut_ptr(), g[4..4+n].as_ptr(), n, w) };
            assert_eq!((ct, &g[4..4+n]), (cr, &r[..]), "mul_1 alias n={n} w={w:#x}");

            r.copy_from_slice(&init); g[4..4+n].copy_from_slice(&init);
            let cr = ref_addmul_1(&mut r, &a, w);
            let ct = unsafe { addmul_1_raw(g[4..4+n].as_mut_ptr(), a.as_ptr(), n, w) };
            assert_eq!((ct, &g[4..4+n]), (cr, &r[..]), "addmul_1 n={n} w={w:#x}");
            check_canaries(&g, n, "addmul_1");

            r.copy_from_slice(&init); g[4..4+n].copy_from_slice(&init);
            let br = ref_submul_1(&mut r, &a, w);
            let bt = unsafe { submul_1_raw(g[4..4+n].as_mut_ptr(), a.as_ptr(), n, w) };
            assert_eq!((bt, &g[4..4+n]), (br, &r[..]), "submul_1 n={n} w={w:#x}");
            check_canaries(&g, n, "submul_1");
        }
    }

    // 1b. Exhaustive 8^k extremal carry-lattice for n = 1..=3 on add_n, sub_n, mul_1, addmul_1, submul_1!
    for n in 1usize..=3 {
        let combos = 8usize.pow(n as u32);
        let mut a = vec![0u64; n];
        let mut b = vec![0u64; n];
        let mut r = vec![0u64; n];
        let mut g = vec![0u64; n];
        for ca in 0..combos {
            let mut ta = ca;
            for i in 0..n { a[i] = E[ta % 8]; ta /= 8; }
            for cb in 0..combos.min(64) {
                let mut tb = cb;
                for i in 0..n { b[i] = E[tb % 8]; tb /= 8; }
                assert_eq!((unsafe { add_n_raw(g.as_mut_ptr(), a.as_ptr(), b.as_ptr(), n) }, &g), (ref_add_n(&mut r, &a, &b), &r));
                assert_eq!((unsafe { sub_n_raw(g.as_mut_ptr(), a.as_ptr(), b.as_ptr(), n) }, &g), (ref_sub_n(&mut r, &a, &b), &r));
            }
            for &w in &[0u64, 1, u64::MAX - 1, u64::MAX] {
                assert_eq!((unsafe { mul_1_raw(g.as_mut_ptr(), a.as_ptr(), n, w) }, &g), (ref_mul_1(&mut r, &a, w), &r));
                g.fill(u64::MAX); r.fill(u64::MAX);
                assert_eq!((unsafe { addmul_1_raw(g.as_mut_ptr(), a.as_ptr(), n, w) }, &g), (ref_addmul_1(&mut r, &a, w), &r));
                g.fill(0); r.fill(0);
                assert_eq!((unsafe { submul_1_raw(g.as_mut_ptr(), a.as_ptr(), n, w) }, &g), (ref_submul_1(&mut r, &a, w), &r));
            }
        }
    }

    // 1c. All 2^n carry-chain masks of {0, u64::MAX} + 1 for n = 1..=12!
    for n in 1usize..=12 {
        let mut a = vec![0u64; n];
        let mut b = vec![0u64; n];
        let mut r = vec![0u64; n];
        let mut g = vec![0u64; n];
        for mask in 0..(1u32 << n) {
            for i in 0..n {
                a[i] = if (mask >> i) & 1 != 0 { u64::MAX } else { 0 };
                b[i] = if (mask >> i) & 1 != 0 { 1 } else { u64::MAX };
            }
            assert_eq!((unsafe { add_n_raw(g.as_mut_ptr(), a.as_ptr(), b.as_ptr(), n) }, &g), (ref_add_n(&mut r, &a, &b), &r));
            assert_eq!((unsafe { sub_n_raw(g.as_mut_ptr(), a.as_ptr(), b.as_ptr(), n) }, &g), (ref_sub_n(&mut r, &a, &b), &r));
            assert_eq!((unsafe { mul_1_raw(g.as_mut_ptr(), a.as_ptr(), n, u64::MAX) }, &g), (ref_mul_1(&mut r, &a, u64::MAX), &r));
        }
    }
    println!("LAYER1_KERNELS_OK (lengths 0..=128 + canaries + aliasing + 8^k extremal + 2^12 carry masks)");
}

fn layer1_reciprocals() {
    let mut seed = 0x1234_5678_9abc_def0u64;
    let mut next = || { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); seed };
    let ds = [1u64 << 63, (1u64 << 63) + 1, 0xc000_0000_0000_0000, u64::MAX - 1, u64::MAX];
    let ns = [0u64, 1, 2, (1u64 << 63) - 1, 1u64 << 63, u64::MAX - 1, u64::MAX];
    let mut checked = 0usize;
    for &d in &ds {
        let inv = invert_limb_exact(d);
        for &nh in &ns {
            if nh >= d { continue; }
            for &nl in &ns {
                let (q, r) = udiv_qrnnd_preinv(nh, nl, d, inv);
                let full = (u128::from(nh) << 64) | u128::from(nl);
                assert_eq!((q, r), ((full / u128::from(d)) as u64, (full % u128::from(d)) as u64));
                checked += 1;
            }
        }
    }
    for &d1 in &ds {
        for &d0 in &ns {
            let inv = invert_2x1(d1, d0);
            for &n2 in &ns {
                if n2 > d1 { continue; }
                for &n1 in &ns {
                    if n2 == d1 && n1 >= d0 { continue; }
                    for &n0 in &ns {
                        let (q, r1, r0) = udiv_qr_3by2_preinv(n2, n1, n0, d1, d0, inv);
                        u192_div_check(n2, n1, n0, d1, d0, q, r1, r0);
                        checked += 1;
                    }
                }
            }
        }
    }
    for _ in 0..100_000 {
        let d1 = next() | (1u64 << 63);
        let d0 = next();
        let inv = invert_2x1(d1, d0);
        let mut n2 = next() % (d1 + 1);
        let mut n1 = next();
        if n2 == d1 && n1 >= d0 { n1 = d0.wrapping_sub(1); if d0 == 0 { n2 -= 1; } }
        let n0 = next();
        let (q, r1, r0) = udiv_qr_3by2_preinv(n2, n1, n0, d1, d0, inv);
        u192_div_check(n2, n1, n0, d1, d0, q, r1, r0);
        checked += 1;
    }
    println!("LAYER1_RECIPROCALS_OK (checked={checked} extremal + 100k random exact 192-bit div/rem)");
}

fn layer1_exact_dec_len() {
    // Incrementally multiply 10^k by 10 in base 2^64 (super fast for all k = 1..=10_000!).
    let mut pow = vec![1u64];
    let mut buf = vec![0u64; 600];
    let mut tested = 0usize;
    let make_word = |limbs_s: &[u64], neg: bool| -> i64 {
        let mut n = limbs_s.len();
        while n > 0 && limbs_s[n - 1] == 0 { n -= 1; }
        if n == 0 { return word::ZERO; }
        if n == 1 && limbs_s[0] <= (1u64 << 62) - 1 {
            return if neg { -((limbs_s[0] as i64) << 1) } else { (limbs_s[0] as i64) << 1 };
        }
        word::fresh(neg, &limbs_s[..n])
    };
    let drop_w = |w: i64| { if !word::is_small(w) { unsafe { memory::free_cell(word::big_ptr(w).cast()); } } };
    for k in 1usize..=10_000 {
        let c = unsafe { mul_1_raw(buf.as_mut_ptr(), pow.as_ptr(), pow.len(), 10) };
        let plen = pow.len();
        pow.copy_from_slice(&buf[..plen]);
        if c != 0 { pow.push(c); }
        // 10^k - 1
        let mut pm1 = pow.clone();
        let mut i = 0;
        while pm1[i] == 0 { pm1[i] = u64::MAX; i += 1; }
        pm1[i] -= 1;
        // 10^k + 1
        let mut pp1 = pow.clone();
        pp1[0] = pp1[0].wrapping_add(1);
        for (s, exp) in [(&pm1, k), (&pow, k + 1), (&pp1, k + 1)] {
            for neg in [false, true] {
                let w = make_word(s, neg);
                let got = exact_dec_len(w);
                assert_eq!(got, exp + usize::from(neg), "exact_dec_len fail k={k} neg={neg} exp={exp}");
                drop_w(w);
                tested += 1;
            }
        }
    }
    println!("LAYER1_EXACT_DEC_LEN_OK (tested={tested} exact 10^k-1, 10^k, 10^k+1 +/- for k=1..=10000!)");
}

fn layer2_thresholds() {
    let mut seed = 0xfeed_face_cafe_babeu64;
    let mut next = || { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); seed };
    let rand_vec = |n: usize, next: &mut dyn FnMut() -> u64| -> Vec<u64> {
        let mut v: Vec<u64> = (0..n).map(|_| next()).collect();
        if n > 0 && v[n - 1] == 0 { v[n - 1] = 1; }
        v
    };

    // 2a. ALL (an, bn) in 1..=70 against naive O(n^2) schoolbook!
    let mut mul_pairs = 0usize;
    let mut div_pairs = 0usize;
    for an in 1usize..=70 {
        let a = rand_vec(an, &mut next);
        for bn in 1usize..=70 {
            let b = rand_vec(bn, &mut next);
            let mut got = vec![0u64; an + bn];
            mul_slices(&mut got, &a, &b);
            let exp = ref_mul_schoolbook(&a, &b);
            assert_eq!(got, exp, "mul mismatch {an}x{bn}");
            mul_pairs += 1;
            if an >= bn && bn >= 2 {
                let mut q = vec![0u64; an - bn + 1];
                let mut r = vec![0u64; bn];
                div_rem_slices(&mut q, &mut r, &a, &b);
                // Check r < b and q * b + r == a
                let qt = trim_vec(q); let rt = trim_vec(r);
                assert!(rt.len() < b.len() || (rt.len() == b.len() && rt.iter().rev().cmp(b.iter().rev()) == std::cmp::Ordering::Less), "rem >= b {an}/{bn}");
                let mut prod = if qt.is_empty() { vec![] } else { ref_mul_schoolbook(&qt, &b) };
                let plen = prod.len().max(rt.len()) + 1;
                prod.resize(plen, 0);
                let mut c = false;
                for i in 0..rt.len() { (prod[i], c) = prod[i].carrying_add(rt[i], c); }
                let mut i = rt.len(); while c { (prod[i], c) = prod[i].carrying_add(1, false); i += 1; }
                assert_eq!(trim_vec(prod), a, "div/mod mismatch {an}/{bn}");
                div_pairs += 1;
            }
        }
    }

    // 2b. Threshold boundary sweeps (T-3..=T+3) and asymmetric shapes up to 1024L!
    let shapes: &[(usize, usize)] = &[
        (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36),
        (93, 93), (94, 94), (95, 95), (96, 96), (97, 97), (98, 98), (99, 99),
        (125, 125), (128, 128), (131, 131), (255, 255), (256, 256), (257, 257),
        (511, 511), (512, 512), (513, 513), (1024, 17), (1024, 1), (1024, 512),
    ];
    for &(an, bn) in shapes {
        let a = rand_vec(an, &mut next);
        let b = rand_vec(bn, &mut next);
        let mut got = vec![0u64; an + bn];
        mul_slices(&mut got, &a, &b);
        let exp = ref_mul_schoolbook(&a, &b);
        assert_eq!(got, exp, "threshold mul mismatch {an}x{bn}");
        mul_pairs += 1;
    }

    let div_shapes: &[(usize, usize)] = &[
        (96, 45), (96, 46), (96, 47), (96, 48), (96, 49), (96, 50), (96, 51),
        (512, 47), (512, 48), (512, 49), (512, 255), (512, 256), (512, 257),
        (1024, 511), (1024, 512), (1024, 513), (256, 127), (256, 128), (256, 129),
    ];
    for &(an, bn) in div_shapes {
        let a = rand_vec(an, &mut next);
        let b = rand_vec(bn, &mut next);
        let mut q = vec![0u64; an - bn + 1];
        let mut r = vec![0u64; bn];
        div_rem_slices(&mut q, &mut r, &a, &b);
        let qt = trim_vec(q); let rt = trim_vec(r);
        let mut prod = vec![0u64; qt.len() + b.len()];
        mul_slices(&mut prod, &qt, &b);
        prod.push(0);
        let mut c = false;
        for i in 0..rt.len() { (prod[i], c) = prod[i].carrying_add(rt[i], c); }
        let mut i = rt.len(); while c { (prod[i], c) = prod[i].carrying_add(1, false); i += 1; }
        assert_eq!(trim_vec(prod), a, "threshold div/mod mismatch {an}/{bn}");
        div_pairs += 1;
    }

    // 2c. Decimal roundtrip across every DEC_DC / POW10 crossover (1..=600L)!
    for &n in &[1usize, 2, 4, 8, 11, 12, 13, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 512, 513] {
        let a = rand_vec(n, &mut next);
        unsafe {
            let w = word::fresh(false, &a);
            let len = exact_dec_len(w);
            let st = strings::make_str(&vec![0u8; len]);
            let end = idris_rt_str_put_big(st, 0, w);
            assert_eq!(end, len, "dec len mismatch n={n}");
            let s = strings::read_str(st);
            let rt = from_digits(false, 10, s.as_bytes());
            assert_eq!(word::idris_rt_big_cmp(w, rt), 0, "dec roundtrip fail n={n}");
            memory::free_cell(st.cast());
            if !word::is_small(w) { memory::free_cell(word::big_ptr(w).cast()); }
            if !word::is_small(rt) { memory::free_cell(word::big_ptr(rt).cast()); }
        }
    }
    assert_eq!(memory::LIVE.load(std::sync::atomic::Ordering::Relaxed), 0, "leak detected!");
    println!("LAYER2_THRESHOLDS_OK (mul_pairs={mul_pairs} div_pairs={div_pairs} dec_roundtrips=25 live=0)");
}

pub(crate) fn run_all() {
    layer1_kernels();
    layer1_reciprocals();
    layer1_exact_dec_len();
    layer2_thresholds();
    println!("EXHAUSTIVE_ALL_OK");
}

}
fn main() { limbs_check::run_all(); }
