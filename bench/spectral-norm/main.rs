// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![feature(portable_simd)]
use std::{array, io, simd::f64x8};

// Eight independent rows preserve the summation order. Consecutive
// triangular denominators differ by i+j+1, or i+j+2 after transpose.
fn multiply<const TRANSPOSE: bool>(input: &[f64], output: &mut [f64]) {
    for (block, rows) in output.chunks_mut(8).enumerate() {
        let i = f64x8::from_array(array::from_fn(|lane| (block * 8 + lane) as f64));
        let one = f64x8::splat(1.);
        let mut denominator = i * (i + one) * f64x8::splat(0.5) + one;
        if !TRANSPOSE {
            denominator += i;
        }
        let mut step = i + f64x8::splat(if TRANSPOSE { 2. } else { 1. });
        let mut sum = f64x8::splat(0.);
        for &x in input {
            sum += (one / denominator) * f64x8::splat(x);
            denominator += step;
            step += one;
        }
        rows.copy_from_slice(&sum.as_array()[..rows.len()]);
    }
}

fn main() {
    let mut input = String::new();
    io::stdin().read_line(&mut input).unwrap();
    let n = input.trim().parse().unwrap();
    let mut u = vec![1.; n];
    let mut v = vec![0.; n];
    let mut tmp = vec![0.; n];
    for _ in 0..10 {
        multiply::<false>(&u, &mut tmp);
        multiply::<true>(&tmp, &mut v);
        multiply::<false>(&v, &mut tmp);
        multiply::<true>(&tmp, &mut u);
    }
    let (mut uv, mut vv) = (0., 0.);
    for (x, y) in u.into_iter().zip(v) {
        uv += x * y;
        vv += y * y;
    }
    println!("{:.9}", (uv / vv).sqrt());
}
