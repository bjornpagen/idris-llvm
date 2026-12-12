// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

#[path = "../rbtree/tree.rs"]
mod tree;

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n = input.trim().parse().unwrap();
    let (saved, count) = tree::build::<true>(n);
    println!("{saved} {count}");
}
