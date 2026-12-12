// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

// Keep parent links contiguous for path compression. Union by rank needs
// at most one plus the binary logarithm of the number of nodes.
struct Forest {
    parent: Vec<usize>,
    rank: Vec<u8>,
}

fn fail(reason: &str) -> ! {
    println!("Error : {reason}");
    std::process::exit(1)
}

impl Forest {
    fn find(&mut self, node: usize, fuel: usize) -> usize {
        if fuel == 0 {
            fail("out of fuel");
        }
        let Some(&next) = self.parent.get(node) else {
            fail("invalid Node")
        };
        if next == node {
            return node;
        }
        let root = self.find(next, fuel - 1);
        self.parent[node] = root;
        self.rank[node] = self.rank[root];
        root
    }

    fn merge_pack(&mut self, distance: usize) {
        let n = self.parent.len();
        for i in 0..n.saturating_sub(distance) {
            let a = self.find(i, n);
            let b = self.find(i + distance, n);
            if a == b {
                continue;
            }
            let (child, root) = if self.rank[a] <= self.rank[b] {
                (a, b)
            } else {
                (b, a)
            };
            if self.rank[child] == self.rank[root] {
                self.rank[root] += 1;
            }
            self.parent[child] = root;
            self.rank[child] = 0;
        }
    }
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n = input.trim().parse().unwrap();
    if n < 2 {
        fail("input must be greater than 1");
    }
    let mut forest = Forest {
        parent: (0..n).collect(),
        rank: vec![1; n],
    };
    for distance in [50000, 10000, 5000, 1000] {
        forest.merge_pack(distance);
    }
    let merged = (0..n).filter(|&i| forest.find(i, n) != i).count();
    println!("ok {merged}");
}
