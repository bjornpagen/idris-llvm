// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! LP64 GMP ABI. All counts passed to mpn are nonnegative signed words.
//! The runtime installs its allocator before the first GMP call.

use super::{Operand, fresh};
use core::{mem::MaybeUninit, slice};

#[repr(C)]
pub(super) struct Z {
    allocated: i32,
    size: i32,
    data: *mut u64,
}

// A borrowed, normalized operand. GMP's source operations leave the
// limbs unchanged even when its C structure holds a non-const pointer.
pub(super) fn view(x: Operand<'_>) -> Z {
    let n = x.d.len() as i32;
    Z {
        allocated: 0,
        size: if x.neg { -n } else { n },
        data: x.d.as_ptr().cast_mut(),
    }
}

// A GMP-owned value lives only for the duration of the operation.
pub(super) fn result(write: impl FnOnce(*mut Z)) -> i64 {
    unsafe {
        let mut z = MaybeUninit::<Z>::uninit();
        __gmpz_init(z.as_mut_ptr());
        let mut z = z.assume_init();
        write(&mut z);
        let d = slice::from_raw_parts(z.data, z.size.unsigned_abs() as usize);
        let answer = fresh(z.size < 0, d);
        __gmpz_clear(&mut z);
        answer
    }
}

unsafe extern "C" {
    fn __gmpz_init(z: *mut Z);
    fn __gmpz_clear(z: *mut Z);
    pub(super) fn __gmpz_set_d(z: *mut Z, value: f64);
    pub(super) fn __gmpz_set_str(z: *mut Z, text: *const u8, base: i32) -> i32;
    pub(super) fn __gmpz_get_str(text: *mut u8, base: i32, z: *const Z) -> *mut u8;
    pub(super) fn __gmpz_sizeinbase(z: *const Z, base: i32) -> usize;
    pub(super) fn __gmpz_and(z: *mut Z, x: *const Z, y: *const Z);
    pub(super) fn __gmpz_ior(z: *mut Z, x: *const Z, y: *const Z);
    pub(super) fn __gmpz_xor(z: *mut Z, x: *const Z, y: *const Z);

    pub(super) fn __gmpn_add(p: *mut u64, x: *const u64, n: usize, y: *const u64, m: usize) -> u64;
    pub(super) fn __gmpn_add_1(p: *mut u64, x: *const u64, n: usize, y: u64) -> u64;
    pub(super) fn __gmpn_sub(p: *mut u64, x: *const u64, n: usize, y: *const u64, m: usize) -> u64;
    pub(super) fn __gmpn_sub_1(p: *mut u64, x: *const u64, n: usize, y: u64) -> u64;
    pub(super) fn __gmpn_mul(p: *mut u64, x: *const u64, n: usize, y: *const u64, m: usize) -> u64;
    pub(super) fn __gmpn_mul_1(p: *mut u64, x: *const u64, n: usize, y: u64) -> u64;
    pub(super) fn __gmpn_divrem_1(
        q: *mut u64,
        extra: usize,
        x: *const u64,
        n: usize,
        y: u64,
    ) -> u64;
    pub(super) fn __gmpn_mod_1(x: *const u64, n: usize, y: u64) -> u64;
    pub(super) fn __gmpn_tdiv_qr(
        q: *mut u64,
        r: *mut u64,
        extra: usize,
        x: *const u64,
        n: usize,
        y: *const u64,
        m: usize,
    );
    pub(super) fn __gmpn_lshift(p: *mut u64, x: *const u64, n: usize, bits: u32) -> u64;
    pub(super) fn __gmpn_rshift(p: *mut u64, x: *const u64, n: usize, bits: u32) -> u64;
    pub(super) fn __gmpn_and_n(p: *mut u64, x: *const u64, y: *const u64, n: usize);
    pub(super) fn __gmpn_ior_n(p: *mut u64, x: *const u64, y: *const u64, n: usize);
    pub(super) fn __gmpn_xor_n(p: *mut u64, x: *const u64, y: *const u64, n: usize);
}
