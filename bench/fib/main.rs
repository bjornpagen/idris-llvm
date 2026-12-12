// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

fn fib(n: u64) -> u64 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    println!("{}", fib(input.trim().parse().unwrap()));
}
