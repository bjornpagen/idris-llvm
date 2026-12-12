// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
use std::io;

// The arena belongs to a single tree. Children are offsets, so a node
// occupies eight bytes even on a 64-bit host. Slot zero is the empty tree.
struct Tree(Vec<[u32; 2]>);

impl Tree {
    fn new(depth: usize) -> Self {
        fn build(nodes: &mut Vec<[u32; 2]>, depth: usize) -> u32 {
            let children = if depth == 0 {
                [0, 0]
            } else {
                [build(nodes, depth - 1), build(nodes, depth - 1)]
            };
            nodes.push(children);
            (nodes.len() - 1) as u32
        }

        assert!(depth < u32::BITS as usize);
        let mut nodes = Vec::with_capacity(1 << (depth + 1));
        nodes.push([0, 0]);
        build(&mut nodes, depth);
        Self(nodes)
    }

    fn check(&self) -> usize {
        fn visit(nodes: &[[u32; 2]], i: u32) -> usize {
            let [l, r] = nodes[i as usize];
            if l == 0 {
                1
            } else {
                1 + visit(nodes, l) + visit(nodes, r)
            }
        }
        visit(&self.0, (self.0.len() - 1) as u32)
    }
}

fn main() {
    let mut input = String::new();
    io::stdin().read_line(&mut input).unwrap();
    let depth = input.trim().parse::<usize>().unwrap().max(6);
    println!(
        "stretch tree of depth {}\t check: {}",
        depth + 1,
        Tree::new(depth + 1).check()
    );
    let long_lived = Tree::new(depth);
    for d in (4..=depth).step_by(2) {
        let iterations = 1 << (depth - d + 4);
        let total: usize = (0..iterations).map(|_| Tree::new(d).check()).sum();
        println!("{iterations}\t trees of depth {d}\t check: {total}");
    }
    println!(
        "long lived tree of depth {depth}\t check: {}",
        long_lived.check()
    );
}
