// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
use std::{
    ffi::{c_int, c_ulong},
    io::{self, Write},
    mem::MaybeUninit,
};

#[repr(C)]
struct Integer {
    allocated: c_int,
    size: c_int,
    limbs: *mut c_ulong,
}

#[link(name = "gmp", kind = "static")]
unsafe extern "C" {
    fn __gmpz_init_set_ui(x: *mut Integer, n: c_ulong);
    fn __gmpz_clear(x: *mut Integer);
    fn __gmpz_addmul_ui(x: *mut Integer, y: *const Integer, n: c_ulong);
    fn __gmpz_submul_ui(x: *mut Integer, y: *const Integer, n: c_ulong);
    fn __gmpz_mul_ui(x: *mut Integer, y: *const Integer, n: c_ulong);
    fn __gmpz_add(x: *mut Integer, y: *const Integer, z: *const Integer);
    fn __gmpz_cmp(x: *const Integer, y: *const Integer) -> c_int;
    fn __gmpz_tdiv_qr(q: *mut Integer, r: *mut Integer, n: *const Integer, d: *const Integer);
    fn __gmpz_get_ui(x: *const Integer) -> c_ulong;
}

impl Integer {
    fn new(x: c_ulong) -> Self {
        let mut n = MaybeUninit::uninit();
        // GMP initializes the three fields and owns the limb storage.
        unsafe {
            __gmpz_init_set_ui(n.as_mut_ptr(), x);
            n.assume_init()
        }
    }
    fn mul(&mut self, k: c_ulong) {
        let p = std::ptr::from_mut(self);
        unsafe { __gmpz_mul_ui(p, p, k) }
    }
}

impl Drop for Integer {
    fn drop(&mut self) {
        unsafe { __gmpz_clear(self) }
    }
}

fn main() -> io::Result<()> {
    let mut input = String::new();
    io::stdin().read_line(&mut input)?;
    let total: usize = input.trim().parse().unwrap();
    let mut out = io::BufWriter::new(io::stdout().lock());
    let [mut n, mut a, mut d, mut t, mut u] = [1, 0, 1, 0, 0].map(Integer::new);
    let mut k = 0;
    let mut digits = 0;
    let mut line = [b' '; 10];
    while digits < total {
        k += 1;
        // GMP permits in-place arithmetic; quotient and remainder have
        // distinct storage. Fold the spigot's 2*n directly into a.
        unsafe { __gmpz_addmul_ui(&mut a, &n, 2) }
        n.mul(k);
        a.mul(2 * k + 1);
        d.mul(2 * k + 1);
        if unsafe { __gmpz_cmp(&a, &n) } < 0 {
            continue;
        }
        let digit = unsafe {
            let q = &raw mut t;
            let r = &raw mut u;
            __gmpz_mul_ui(q, &n, 3);
            __gmpz_add(q, q, &a);
            __gmpz_tdiv_qr(q, r, q, &d);
            __gmpz_add(r, r, &n);
            if __gmpz_cmp(&d, r) <= 0 {
                continue;
            }
            __gmpz_get_ui(q)
        };
        line[digits % 10] = b'0' + digit as u8;
        digits += 1;
        if digits % 10 == 0 || digits == total {
            out.write_all(&line)?;
            writeln!(out, "\t:{digits}")?;
            line.fill(b' ');
        }
        if digits == total {
            break;
        }
        unsafe { __gmpz_submul_ui(&mut a, &d, digit) }
        a.mul(10);
        n.mul(10);
    }
    out.flush()
}
