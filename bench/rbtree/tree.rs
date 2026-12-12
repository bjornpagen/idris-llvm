// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

type Id = u32;

#[derive(Clone, Copy, Default)]
struct Node {
    child: [Id; 2],
    key: u32,
    value: bool,
    red: bool,
}

struct Tree {
    nodes: Vec<Node>,
    // Every saved root points exclusively into this immutable prefix.
    frozen: usize,
}

impl Tree {
    #[inline]
    fn put(&mut self, id: Id, node: Node) -> Id {
        if (id as usize) < self.frozen {
            let fresh = Id::try_from(self.nodes.len()).unwrap();
            self.nodes.push(node);
            fresh
        } else {
            self.nodes[id as usize] = node;
            id
        }
    }

    #[inline]
    fn balance(&mut self, id: Id, mut top: Node, side: usize) -> Id {
        let other = 1 - side;
        let c = top.child[side];
        let mut child = self.nodes[c as usize];
        let grand_side = if self.nodes[child.child[0] as usize].red {
            0
        } else if self.nodes[child.child[1] as usize].red {
            1
        } else {
            return self.put(id, top);
        };
        let g = child.child[grand_side];
        let mut grand = self.nodes[g as usize];

        if grand_side == side {
            // Outer red grandchild. Rotate once around the child.
            top.child[side] = child.child[other];
            grand.red = false;
            child.child[side] = self.put(g, grand);
            child.child[other] = self.put(id, top);
            self.put(c, child)
        } else {
            // Inner red grandchild. Promote it between two black nodes.
            child.child[other] = grand.child[side];
            top.child[side] = grand.child[other];
            child.red = false;
            grand.child[side] = self.put(c, child);
            grand.child[other] = self.put(id, top);
            self.put(g, grand)
        }
    }

    fn insert(&mut self, id: Id, key: u32, value: bool) -> Id {
        if id == 0 {
            return self.put(
                0,
                Node {
                    key,
                    value,
                    red: true,
                    child: [0; 2],
                },
            );
        }
        let mut node = self.nodes[id as usize];
        if key == node.key {
            node.value = value;
        } else {
            let side = usize::from(key > node.key);
            let child = node.child[side];
            let rebalance = !node.red && self.nodes[child as usize].red;
            node.child[side] = self.insert(child, key, value);
            if rebalance {
                return self.balance(id, node, side);
            }
        }
        self.put(id, node)
    }

    fn count(&self, mut id: Id) -> usize {
        let mut total = 0;
        while id != 0 {
            let node = self.nodes[id as usize];
            total += self.count(node.child[0]) + usize::from(node.value);
            id = node.child[1];
        }
        total
    }
}

pub fn build<const CHECKPOINTS: bool>(n: u32) -> (usize, usize) {
    let mut tree = Tree {
        nodes: Vec::with_capacity(n as usize + 1),
        frozen: 1,
    };
    tree.nodes.push(Node::default()); // The shared black leaf.
    let mut roots = Vec::new();
    let mut root = 0;
    for k in (1..=n).rev() {
        let key = if CHECKPOINTS { k } else { k - 1 };
        let blacken = !CHECKPOINTS || tree.nodes[root as usize].red;
        root = tree.insert(root, key, key.is_multiple_of(10));
        if blacken {
            tree.nodes[root as usize].red = false;
        }
        if CHECKPOINTS && key.is_multiple_of(5) {
            roots.push(root);
            tree.frozen = tree.nodes.len();
        }
    }
    if CHECKPOINTS {
        roots.push(root);
    }
    let nonempty = roots.into_iter().filter(|&id| id != 0).count();
    (nonempty, tree.count(root))
}
