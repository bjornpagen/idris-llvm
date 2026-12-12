// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

fn tak(x: i64, y: i64, z: i64) -> i64 {
    if y >= x {
        return z;
    }
    tak(tak(x - 1, y, z), tak(y - 1, z, x), tak(z - 1, x, y))
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n: i64 = input.trim().parse().unwrap();
    let mut total = 0;
    for k in (1..=1000).rev() {
        total += tak(n + k % 2, 2 * n / 3, n / 3);
    }
    println!("{total}");
}
