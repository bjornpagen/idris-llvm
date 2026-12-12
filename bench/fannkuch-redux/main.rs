// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![feature(portable_simd)]
use std::{
    array, io,
    simd::{simd_swizzle, u8x16},
};

#[inline(always)]
fn flip(p: u8x16, index: u8x16) -> u8x16 {
    let k = simd_swizzle!(p, [0; 16]);
    let rev = k - index;
    #[cfg(target_arch = "aarch64")]
    {
        // Out-of-range table lanes preserve the original byte. The
        // subtraction wraps precisely in the suffix past k.
        unsafe { std::arch::aarch64::vqtbx1q_u8(p.into(), p.into(), rev.into()).into() }
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        use std::simd::{Select, cmp::SimdPartialOrd};
        k.simd_ge(index).select(p.swizzle_dyn(rev), p)
    }
}

fn main() {
    let mut input = String::new();
    io::stdin().read_line(&mut input).unwrap();
    let n: usize = input.trim().parse().unwrap();
    assert!((1..=16).contains(&n));
    let rotate: [_; 16] = array::from_fn(|k| {
        u8x16::from_array(array::from_fn(|i| {
            (if i < k {
                i + 1
            } else if i == k {
                0
            } else {
                i
            }) as u8
        }))
    });
    let index = u8x16::from_array(array::from_fn(|i| i as u8));
    let mut p = index;
    let mut count = [0; 16];
    let (mut checksum, mut max) = (0, 0);
    // Each adjacent pair differs by a swap. The next carry undoes it,
    // so the even permutation can stay in its register between pairs.
    'permutations: while n >= 2 {
        let (mut left, mut right) = (p, p.swizzle_dyn(rotate[1]));
        let (mut a, mut b) = (0, 0);
        while (left[0] | right[0]) != 0 {
            a += i32::from(left[0] != 0);
            b += i32::from(right[0] != 0);
            left = flip(left, index);
            right = flip(right, index);
        }
        checksum += a - b;
        max = max.max(a).max(b);
        for k in 2..n {
            p = p.swizzle_dyn(rotate[k]);
            count[k] += 1;
            if count[k] <= k {
                continue 'permutations;
            }
            count[k] = 0;
        }
        break;
    }
    println!("{checksum}\nPfannkuchen({n}) = {max}");
}
