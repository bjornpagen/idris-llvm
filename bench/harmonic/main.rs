// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

#![feature(portable_simd)]
use std::simd::f64x2;

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n: u64 = input.trim().parse().unwrap();
    let (mut harmonic, mut alternating) = (0.0, 0.0);
    // Only the divisions are independent. Both sums retain input order.
    for i in (2..=n).step_by(2) {
        let pair = f64x2::from_array([(i - 1) as f64, i as f64]);
        let [odd, even] = (f64x2::splat(1.0) / pair).to_array();
        harmonic = (harmonic + odd) + even;
        alternating = (alternating + odd) - even;
    }
    if n & 1 != 0 {
        let last = 1.0 / n as f64;
        harmonic += last;
        alternating += last;
    }
    println!("{harmonic:.9}\n{alternating:.9}");
}
