// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![feature(portable_simd)]
use std::io::{self, Write};
use std::simd::{cmp::SimdPartialOrd, f64x8};

fn octet(cr: f64x8, ci: f64x8) -> u8 {
    let mut zr = f64x8::splat(0.);
    let mut zi = zr;
    let mut inside = 0xffu8;
    for _ in 0..50 {
        let rr = zr * zr;
        let ii = zi * zi;
        inside &= (rr + ii).simd_le(f64x8::splat(4.)).to_bitmask() as u8;
        if inside == 0 {
            break;
        }
        zi = (zr + zr) * zi + ci;
        zr = rr - ii + cr;
    }
    inside.reverse_bits()
}

fn main() -> io::Result<()> {
    let mut input = String::new();
    io::stdin().read_line(&mut input)?;
    let n: usize = input.trim().parse().unwrap();
    let mut out = io::BufWriter::with_capacity(128 << 10, io::stdout().lock());
    writeln!(out, "P4\n{n} {n}")?;
    let real: Vec<_> = (0..n)
        .step_by(8)
        .map(|x| {
            f64x8::from_array(std::array::from_fn(|k| {
                if x + k < n {
                    2. * (x + k) as f64 / n as f64 - 1.5
                } else {
                    3.
                }
            }))
        })
        .collect();
    let mut row = vec![0; real.len()];
    for y in 0..n {
        let ci = f64x8::splat(2. * y as f64 / n as f64 - 1.);
        for (byte, &cr) in row.iter_mut().zip(&real) {
            *byte = octet(cr, ci);
        }
        out.write_all(&row)?;
    }
    out.flush()
}
