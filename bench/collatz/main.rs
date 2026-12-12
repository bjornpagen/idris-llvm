// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n: u64 = input.trim().parse().unwrap();
    let (mut best, mut start) = (0, 1);
    for i in 1..n {
        let mut m = i;
        let mut steps = 0;
        while m != 1 {
            m = if m & 1 == 0 { m / 2 } else { 3 * m + 1 };
            steps += 1;
        }
        if steps > best {
            (best, start) = (steps, i);
        }
    }
    println!("{start}");
}
