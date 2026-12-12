// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Shared by the parser variants. Parse one line as JSON, then try the
// expression grammar from the original cursor if JSON left any input.
use std::io::{self, BufRead};

#[derive(Clone, Copy)]
struct Parser<'a>(&'a [u8]);

impl Parser<'_> {
    fn skip(&mut self) {
        self.0 = self.0.trim_ascii_start();
    }

    fn take(&mut self, byte: u8) -> bool {
        if self.0.first() != Some(&byte) {
            return false;
        }
        self.0 = &self.0[1..];
        self.skip();
        true
    }

    fn string(&mut self) -> Option<()> {
        let bytes = self.0.strip_prefix(b"\"")?;
        let end = bytes.iter().position(|&b| b == b'"')?;
        self.0 = &bytes[end + 1..];
        self.skip();
        Some(())
    }

    fn number(&mut self) -> Option<i64> {
        let neg = self.0.starts_with(b"-");
        let mut bytes = &self.0[neg as usize..];
        let [first @ b'0'..=b'9', rest @ ..] = bytes else {
            return None;
        };
        let mut acc = i64::from(first - b'0');
        bytes = rest;
        while let [d @ b'0'..=b'9', rest @ ..] = bytes {
            acc = acc * 10 + i64::from(d - b'0');
            bytes = rest;
        }
        self.0 = bytes;
        self.skip();
        Some(if neg { -acc } else { acc })
    }

    fn value(&mut self) -> Option<(i64, i64)> {
        let mut nodes = 1;
        let mut sum = 0;
        match self.0.first()? {
            b'n' => self.0 = self.0.strip_prefix(b"null")?.trim_ascii_start(),
            b't' => self.0 = self.0.strip_prefix(b"true")?.trim_ascii_start(),
            b'f' => self.0 = self.0.strip_prefix(b"false")?.trim_ascii_start(),
            b'"' => self.string()?,
            b'[' | b'{' => {
                let object = self.0[0] == b'{';
                let end = if object { b'}' } else { b']' };
                self.0 = &self.0[1..];
                self.skip();
                if !self.take(end) {
                    loop {
                        if object {
                            self.string()?;
                            self.take(b':').then_some(())?;
                        }
                        let (count, total) = self.value()?;
                        nodes += count;
                        sum += total;
                        if !self.take(b',') {
                            self.take(end).then_some(())?;
                            break;
                        }
                    }
                }
            }
            _ => sum = self.number()?,
        }
        Some((nodes, sum))
    }

    fn factor(&mut self) -> Option<i64> {
        if self.take(b'(') {
            let n = self.expression()?;
            self.take(b')').then_some(n)
        } else {
            self.number()
        }
    }

    fn term(&mut self) -> Option<i64> {
        let mut n = self.factor()?;
        loop {
            if self.take(b'*') {
                n *= self.factor()?;
            } else if self.take(b'/') {
                n = n.checked_div_euclid(self.factor()?)?;
            } else {
                return Some(n);
            }
        }
    }

    fn expression(&mut self) -> Option<i64> {
        let mut n = self.term()?;
        loop {
            if self.take(b'+') {
                n += self.term()?;
            } else if self.take(b'-') {
                n -= self.term()?;
            } else {
                return Some(n);
            }
        }
    }
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut line = Vec::new();
    let (mut json, mut nodes, mut numbers) = (0i64, 0, 0);
    let (mut expressions, mut total, mut errors) = (0i64, 0, 0i64);
    loop {
        line.clear();
        input.read_until(b'\n', &mut line)?;
        if line.last() == Some(&b'\n') {
            line.pop();
        }
        if line.is_empty() {
            break;
        }
        let start = Parser(line.trim_ascii_start());
        let mut p = start;
        if let Some((count, sum)) = p.value().filter(|_| p.0.is_empty()) {
            json += 1;
            nodes += count;
            numbers += sum;
            continue;
        }
        p = start;
        if let Some(n) = p.expression().filter(|_| p.0.is_empty()) {
            expressions += 1;
            total += n;
        } else {
            errors += 1;
        }
    }
    println!("json {json} size {nodes} sum {numbers}");
    println!("expr {expressions} sum {total}");
    println!("error {errors}");
    Ok(())
}
