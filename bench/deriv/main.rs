// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

type Id = u32;
const ZERO: Id = 0;
const ONE: Id = 1;
const NEG_ONE: Id = 2;

#[derive(Clone, Copy, PartialEq)]
enum Op {
    Add,
    Mul,
}
use Op::*;

impl Op {
    fn apply(self, x: i64, y: i64) -> i64 {
        match self {
            Add => x.wrapping_add(y),
            Mul => x.wrapping_mul(y),
        }
    }
}

#[derive(Clone, Copy)]
enum Expr {
    Val(i64),
    Var(char),
    Pair(Op, Id, Id),
    Pow(Id, Id),
    Ln(Id),
}
use Expr::*;

// Every expression is immutable. Shared subterms are handles into a
// single arena, and all derivatives have the same lifetime.
struct Arena(Vec<Expr>);

fn pown(a: i64, n: i64) -> i64 {
    if n == 0 {
        return 1;
    }
    if n == 1 {
        return a;
    }
    let b = pown(a, n / 2);
    let sq = b.wrapping_mul(b);
    if n % 2 == 0 { sq } else { sq.wrapping_mul(a) }
}

impl Arena {
    fn get(&self, id: Id) -> Expr {
        self.0[id as usize]
    }

    fn push(&mut self, node: Expr) -> Id {
        let id = Id::try_from(self.0.len()).unwrap();
        self.0.push(node);
        id
    }

    fn literal(&mut self, n: i64) -> Id {
        match n {
            0 => ZERO,
            1 => ONE,
            -1 => NEG_ONE,
            _ => self.push(Val(n)),
        }
    }

    // Normalize constants to the left and associate equal operators to the right.
    fn combine(&mut self, op: Op, f: Id, g: Id) -> Id {
        let identity = match op {
            Add => ZERO,
            Mul => ONE,
        };
        if op == Mul && (f == ZERO || g == ZERO) {
            return ZERO;
        }
        if f == identity {
            return g;
        }
        if g == identity {
            return f;
        }
        match (self.get(f), self.get(g)) {
            (Val(n), Val(m)) => return self.literal(op.apply(n, m)),
            (_, Val(_)) => return self.combine(op, g, f),
            (lhs, Pair(tag, a, b)) if tag == op => {
                if let Val(m) = self.get(a) {
                    if let Val(n) = lhs {
                        let c = self.literal(op.apply(n, m));
                        return self.combine(op, c, b);
                    }
                    let rest = self.combine(op, f, b);
                    return self.combine(op, a, rest);
                }
            }
            _ => {}
        }
        if let Pair(tag, a, b) = self.get(f)
            && tag == op
        {
            let rest = self.combine(op, b, g);
            return self.combine(op, a, rest);
        }
        self.push(Pair(op, f, g))
    }

    fn pow(&mut self, f: Id, g: Id) -> Id {
        match (self.get(f), self.get(g)) {
            (Val(a), Val(n)) => self.literal(pown(a, n)),
            (_, Val(0)) => ONE,
            (_, Val(1)) => f,
            (Val(0), _) => ZERO,
            _ => self.push(Pow(f, g)),
        }
    }

    fn derivative(&mut self, x: char, id: Id) -> Id {
        match self.get(id) {
            Val(_) => ZERO,
            Var(y) => {
                if x == y {
                    ONE
                } else {
                    ZERO
                }
            }
            Pair(Add, f, g) => {
                let df = self.derivative(x, f);
                let dg = self.derivative(x, g);
                self.combine(Add, df, dg)
            }
            Pair(Mul, f, g) => {
                let dg = self.derivative(x, g);
                let left = self.combine(Mul, f, dg);
                let df = self.derivative(x, f);
                let right = self.combine(Mul, g, df);
                self.combine(Add, left, right)
            }
            Pow(f, g) => {
                let df = self.derivative(x, f);
                let gdf = self.combine(Mul, g, df);
                let inv = self.pow(f, NEG_ONE);
                let left = self.combine(Mul, gdf, inv);
                let log = if f == ONE { ZERO } else { self.push(Ln(f)) };
                let dg = self.derivative(x, g);
                let right = self.combine(Mul, log, dg);
                let sum = self.combine(Add, left, right);
                self.combine(Mul, id, sum)
            }
            Ln(f) => {
                let df = self.derivative(x, f);
                let inv = self.pow(f, NEG_ONE);
                self.combine(Mul, df, inv)
            }
        }
    }

    fn count(&self, mut id: Id) -> usize {
        let mut total = 0;
        loop {
            match self.get(id) {
                Var(_) | Val(_) => return total + 1,
                Ln(f) => id = f,
                Pair(_, f, g) | Pow(f, g) => {
                    total += self.count(f);
                    id = g;
                }
            }
        }
    }
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n: usize = input.trim().parse().unwrap();
    let mut terms = Arena(vec![Val(0), Val(1), Val(-1)]);
    let x = terms.push(Var('x'));
    let mut expr = terms.pow(x, x);
    for i in 1..=n {
        expr = terms.derivative('x', expr);
        println!("{i} count: {}", terms.count(expr));
    }
}
