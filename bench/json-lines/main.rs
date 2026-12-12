// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
use std::io::{self, Write};

struct Generator {
    seed: u32,
    bytes: Vec<u8>,
}

impl Generator {
    fn roll(&mut self, limit: u32) -> u32 {
        self.seed = self.seed.wrapping_mul(1103515245).wrapping_add(12345) & 0x7fff_ffff;
        (self.seed >> 16) % limit
    }

    fn number(&mut self, n: u32) {
        // All rolls and member indices fit in at most three decimal places.
        if n >= 100 {
            self.bytes.push(b'0' + (n / 100) as u8);
        }
        if n >= 10 {
            self.bytes.push(b'0' + (n / 10 % 10) as u8);
        }
        self.bytes.push(b'0' + (n % 10) as u8);
    }

    fn members(&mut self, depth: u32, count: u32) {
        self.bytes.push(b'{');
        for i in 0..count {
            if i != 0 {
                self.bytes.extend_from_slice(b", ");
            }
            self.bytes.extend_from_slice(b"\"m");
            self.number(i);
            self.bytes.extend_from_slice(b"\": ");
            self.value(depth);
        }
        self.bytes.push(b'}');
    }

    fn value(&mut self, depth: u32) {
        match self.roll(if depth < 3 { 8 } else { 6 }) {
            0 => self.bytes.extend_from_slice(b"null"),
            1 => self.bytes.extend_from_slice(b"true"),
            2 => self.bytes.extend_from_slice(b"false"),
            5 => {
                let n = self.roll(100);
                self.bytes.extend_from_slice(b"\"k");
                self.number(n);
                self.bytes.push(b'"');
            }
            6 => {
                self.bytes.push(b'[');
                for i in 0..self.roll(4) {
                    if i != 0 {
                        self.bytes.extend_from_slice(b", ");
                    }
                    self.value(depth + 1);
                }
                self.bytes.push(b']');
            }
            7 => {
                let n = self.roll(4);
                self.members(depth + 1, n);
            }
            _ => {
                let n = self.roll(1000);
                // The sign draw also advances the sequence for zero.
                if self.roll(4) == 0 && n > 0 {
                    self.bytes.push(b'-');
                }
                self.number(n);
            }
        }
    }

    fn expression(&mut self, nested: bool) {
        let terms = self.roll(3) + if nested { 1 } else { 2 };
        for i in 0..terms {
            if i != 0 {
                let op = if self.roll(2) == 0 { b" + " } else { b" - " };
                self.bytes.extend_from_slice(op);
            }
            for j in 0..=self.roll(2) {
                if j != 0 {
                    self.bytes.extend_from_slice(b" * ");
                }
                if !nested && self.roll(4) == 0 {
                    self.bytes.push(b'(');
                    self.expression(true);
                    self.bytes.push(b')');
                } else {
                    let n = self.roll(100);
                    self.number(n);
                }
            }
        }
    }
}

fn main() -> io::Result<()> {
    let mut input = String::new();
    io::stdin().read_line(&mut input)?;
    let count: usize = input.trim().parse().unwrap();
    let mut out = io::stdout().lock();
    const CHUNK: usize = 64 * 1024;
    let mut g = Generator {
        seed: 42,
        bytes: Vec::with_capacity(CHUNK + 1024),
    };
    for i in 0..count {
        if i % 16 == 15 {
            let a = g.roll(100);
            let b = g.roll(100);
            g.bytes.push(b'[');
            g.number(a);
            g.bytes.extend_from_slice(b", ");
            g.number(b);
        } else if i % 2 == 0 {
            let n = 3 + g.roll(4);
            g.members(1, n);
        } else {
            g.expression(false);
        }
        g.bytes.push(b'\n');
        if g.bytes.len() >= CHUNK {
            out.write_all(&g.bytes)?;
            g.bytes.clear();
        }
    }
    out.write_all(&g.bytes)?;
    out.flush()
}
