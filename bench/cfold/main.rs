// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

type Id = u32;

#[derive(Clone, Copy, PartialEq)]
pub enum Op {
    Add,
    Mul,
}

impl Op {
    fn apply(self, a: i64, b: i64) -> i64 {
        match self {
            Self::Add => a.wrapping_add(b),
            Self::Mul => a.wrapping_mul(b),
        }
    }
}

#[derive(Clone, Copy)]
enum Expr {
    Var,
    Val(i64),
    Bin(Op, Id, Id),
}
use Expr::*;

fn build(nodes: &mut Vec<Expr>, n: u32, v: i64) -> Id {
    let expr = if n == 0 {
        if v == 0 { Var } else { Val(v) }
    } else {
        let a = build(nodes, n - 1, v + 1);
        let b = build(nodes, n - 1, (v - 1).max(0));
        Bin(Op::Add, a, b)
    };
    let id = Id::try_from(nodes.len()).unwrap();
    nodes.push(expr);
    id
}

// The unshared tree lets append splice the old parent into the left
// chain. Returning its last operator avoids walking that chain again.
fn reassoc(nodes: &mut [Expr], id: Id) -> (Id, Id) {
    let Bin(op, a, b) = nodes[id as usize] else {
        return (id, id);
    };
    let (l, last_l) = reassoc(nodes, a);
    let (r, last_r) = reassoc(nodes, b);
    let tail = if matches!(nodes[r as usize], Bin(tag, _, _) if op == tag) {
        last_r
    } else {
        id
    };
    if let Bin(tag, x, y) = nodes[last_l as usize]
        && tag == op
    {
        nodes[last_l as usize] = Bin(op, x, id);
        nodes[id as usize] = Bin(op, y, r);
        (l, tail)
    } else {
        nodes[id as usize] = Bin(op, l, r);
        (id, tail)
    }
}

fn fold(nodes: &mut [Expr], root: Id) {
    // Record only operators. Reversing parent order folds children first
    // even on a spine too deep for the native stack.
    let mut order = Vec::with_capacity(nodes.len() / 2);
    if matches!(nodes[root as usize], Bin(..)) {
        order.push(root);
    }
    let mut i = 0;
    while i < order.len() {
        if let Bin(_, l, r) = nodes[order[i] as usize] {
            for child in [l, r] {
                if matches!(nodes[child as usize], Bin(..)) {
                    order.push(child);
                }
            }
        }
        i += 1;
    }
    for id in order.into_iter().rev() {
        let Bin(op, l, r) = nodes[id as usize] else {
            unreachable!()
        };
        let Val(a) = nodes[l as usize] else { continue };
        match nodes[r as usize] {
            Val(b) => nodes[id as usize] = Val(op.apply(a, b)),
            Bin(tag, x, y) if tag == op => {
                let (b, f) = match (nodes[x as usize], nodes[y as usize]) {
                    (_, Val(b)) => (b, x),
                    (Val(b), _) => (b, y),
                    _ => continue,
                };
                nodes[l as usize] = Val(op.apply(a, b));
                nodes[id as usize] = Bin(op, l, f);
            }
            _ => {}
        }
    }
}

fn eval(nodes: &[Expr], mut id: Id) -> i64 {
    let op = match nodes[id as usize] {
        Var => return 0,
        Val(v) => return v,
        Bin(op, _, _) => op,
    };
    let mut acc = i64::from(op == Op::Mul);
    while let Bin(tag, a, b) = nodes[id as usize]
        && tag == op
    {
        acc = op.apply(acc, eval(nodes, a));
        id = b;
    }
    op.apply(acc, eval(nodes, id))
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n: u32 = input.trim().parse().unwrap();
    let mut nodes = Vec::with_capacity((2usize << n) - 1);
    let root = build(&mut nodes, n, 1);
    let before = eval(&nodes, root);
    let (root, _) = reassoc(&mut nodes, root);
    fold(&mut nodes, root);
    let after = eval(&nodes, root);
    println!("{before} {after}");
}
