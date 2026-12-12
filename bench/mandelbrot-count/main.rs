// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

#![feature(portable_simd)]
use std::simd::{cmp::SimdPartialOrd, f64x2, mask64x2};

fn count_pair(cr: f64x2, ci: f64x2) -> [bool; 2] {
    let (mut zr, mut zi) = (f64x2::splat(0.0), f64x2::splat(0.0));
    let mut inside = mask64x2::splat(true);
    for _ in 0..50 {
        let (rr, ii) = (zr * zr, zi * zi);
        inside &= (rr + ii).simd_le(f64x2::splat(4.0));
        if !inside.any() {
            break;
        }
        zi = (zr + zr) * zi + ci;
        zr = rr - ii + cr;
    }
    inside.to_array()
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n: usize = input.trim().parse().unwrap();
    let mut count = 0usize;
    let real = |x| 2.0 * x as f64 / n as f64 - 1.5;
    for y in 0..n {
        let ci = f64x2::splat(2.0 * y as f64 / n as f64 - 1.0);
        for x in (0..n).step_by(2) {
            let cr = f64x2::from_array([real(x), real(x + 1)]);
            let [a, b] = count_pair(cr, ci);
            count += usize::from(a) + usize::from(x + 1 < n && b);
        }
    }
    println!("{count}");
}
