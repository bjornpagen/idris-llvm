// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

fn partition(a: &mut [u32]) -> usize {
    let last = a.len() - 1;
    let mid = last / 2;
    if a[mid] < a[0] {
        a.swap(0, mid);
    }
    if a[last] < a[0] {
        a.swap(0, last);
    }
    if a[mid] < a[last] {
        a.swap(mid, last);
    }
    let pivot = a[last];
    let mut i = 0;
    for j in 0..last {
        if a[j] < pivot {
            a.swap(i, j);
            i += 1;
        }
    }
    a.swap(i, last);
    i
}

fn sort(mut a: &mut [u32]) {
    while a.len() > 1 {
        let pivot = partition(a);
        let (left, right) = a.split_at_mut(pivot + 1);
        sort(left);
        a = right;
    }
}

fn sizes(n: usize) -> Option<u64> {
    let mut sum = 0;
    for len in 0..n {
        let mut seed = len as u32;
        let mut a: Vec<_> = (0..len)
            .map(|_| {
                let x = seed;
                seed = x.wrapping_mul(1664525).wrapping_add(1013904223);
                x
            })
            .collect();
        sort(&mut a);
        if !a.is_sorted() {
            return None;
        }
        if len != 0 {
            sum += u64::from(a[len / 2]);
        }
    }
    Some(sum)
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n = input.trim().parse().unwrap();
    let mut total = 0;
    for _ in 0..n {
        let Some(sum) = sizes(n) else {
            println!("array is not sorted");
            return;
        };
        total += sum;
    }
    println!("{total}");
}
