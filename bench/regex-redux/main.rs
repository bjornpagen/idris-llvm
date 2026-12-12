// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
use std::io::{self, Read};

// The game's patterns are alternatives of sequences of byte classes.
// A wildcard, a literal and a complemented class all fit the same set.
struct Atom {
    bytes: [u64; 4],
    star: bool,
}

fn parse(pattern: &str) -> Vec<Vec<Atom>> {
    let mut chars = pattern.bytes().peekable();
    let mut branches = Vec::new();
    loop {
        let mut sequence = Vec::new();
        while let Some(c) = chars.next_if(|&b| b != b'|') {
            let mut bytes = [0; 4];
            let mut insert = |b: u8| bytes[b as usize / 64] |= 1u64 << (b % 64);
            match c {
                b'[' => {
                    let negate = chars.next_if_eq(&b'^').is_some();
                    for b in chars.by_ref() {
                        if b == b']' {
                            break;
                        }
                        insert(b);
                    }
                    if negate {
                        bytes = bytes.map(|x| !x);
                    }
                }
                b'.' => {
                    insert(b'\n');
                    bytes = bytes.map(|x| !x);
                }
                b'\\' => insert(chars.next().unwrap()),
                _ => insert(c),
            }
            sequence.push(Atom {
                bytes,
                star: chars.next_if_eq(&b'*').is_some(),
            });
        }
        branches.push(sequence);
        if chars.next().is_none() {
            return branches;
        }
    }
}

enum State {
    Accept,
    Read([u64; 4], usize),
    Split(u64),
}

fn compile(branches: Vec<Vec<Atom>>) -> (Vec<State>, u64) {
    let mut states = vec![State::Accept];
    let mut start = 0;
    for branch in branches {
        let mut next = 0;
        for Atom { bytes, star } in branch.into_iter().rev() {
            let ix = states.len();
            if star {
                states.push(State::Split((1 << next) | (1 << (ix + 1))));
                states.push(State::Read(bytes, ix));
            } else {
                states.push(State::Read(bytes, next));
            }
            next = ix;
        }
        start |= 1 << next;
    }
    (states, start)
}

fn closure(states: &[State], mut mask: u64) -> u64 {
    let mut pending = mask;
    while pending != 0 {
        let i = pending.trailing_zeros();
        pending &= pending - 1;
        if let State::Split(targets) = states[i as usize] {
            pending |= targets & !mask;
            mask |= targets;
        }
    }
    mask
}

const DEAD: u16 = u16::MAX;
struct Dfa {
    rows: Vec<[u16; 256]>,
    accept: Vec<bool>,
}

impl Dfa {
    fn new(pattern: &str) -> Self {
        let (states, start) = compile(parse(pattern));
        let mut masks = vec![closure(&states, start)];
        let mut rows = Vec::new();
        while rows.len() < masks.len() {
            let active = masks[rows.len()];
            let mut row = [DEAD; 256];
            for (byte, transition) in row.iter_mut().enumerate() {
                let mut next = 0;
                let mut pending = active;
                while pending != 0 {
                    let i = pending.trailing_zeros();
                    pending &= pending - 1;
                    if let State::Read(bytes, dest) = states[i as usize] {
                        if (bytes[byte / 64] >> (byte % 64)) & 1 != 0 {
                            next |= 1 << dest;
                        }
                    }
                }
                if next == 0 {
                    continue;
                }
                let mask = closure(&states, next);
                let id = match masks.iter().position(|&m| m == mask) {
                    Some(ix) => ix,
                    None => {
                        masks.push(mask);
                        masks.len() - 1
                    }
                };
                *transition = id as u16;
            }
            rows.push(row);
        }
        let accept = masks.iter().map(|m| m & 1 != 0).collect();
        Self { rows, accept }
    }

    // Consume the longest match at each start. Nonmatches only need
    // one transition through the first row in the common case.
    fn scan(&self, input: &[u8], mut found: impl FnMut(usize, usize)) {
        let first = &self.rows[0];
        let mut start = 0;
        while start < input.len() {
            let mut state = first[input[start] as usize];
            if state == DEAD {
                start += 1;
                continue;
            }
            let mut best = start;
            let mut end = start + 1;
            loop {
                if self.accept[state as usize] {
                    best = end;
                }
                if end == input.len() {
                    break;
                }
                state = self.rows[state as usize][input[end] as usize];
                if state == DEAD {
                    break;
                }
                end += 1;
            }
            if best > start {
                found(start, best);
                start = best;
            } else {
                start += 1;
            }
        }
    }

    fn replace(&self, input: &[u8], repl: &[u8], out: &mut Vec<u8>) {
        out.clear();
        out.reserve(input.len());
        let mut cursor = 0;
        self.scan(input, |from, end| {
            out.extend_from_slice(&input[cursor..from]);
            out.extend_from_slice(repl);
            cursor = end;
        });
        out.extend_from_slice(&input[cursor..]);
    }
}

fn main() -> io::Result<()> {
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    let input_len = input.len();
    let mut seq = Vec::new();
    Dfa::new(">.*\n|\n").replace(&input, b"", &mut seq);
    let seq_len = seq.len();
    for pattern in [
        "agggtaaa|tttaccct",
        "[cgt]gggtaaa|tttaccc[acg]",
        "a[act]ggtaaa|tttacc[agt]t",
        "ag[act]gtaaa|tttac[agt]ct",
        "agg[act]taaa|ttta[agt]cct",
        "aggg[acg]aaa|ttt[cgt]ccct",
        "agggt[cgt]aa|tt[acg]accct",
        "agggta[cgt]a|t[acg]taccct",
        "agggtaa[cgt]|[acg]ttaccct",
    ] {
        let mut count = 0usize;
        Dfa::new(pattern).scan(&seq, |_, _| count += 1);
        println!("{pattern} {count}");
    }
    for (pattern, repl) in [
        ("tHa[Nt]", "<4>"),
        ("aND|caN|Ha[DS]|WaS", "<3>"),
        ("a[NSt]|BY", "<2>"),
        ("<[^>]*>", "|"),
        (r"\|[^|][^|]*\|", "-"),
    ] {
        Dfa::new(pattern).replace(&seq, repl.as_bytes(), &mut input);
        std::mem::swap(&mut seq, &mut input);
    }
    println!("\n{input_len}\n{seq_len}\n{}", seq.len());
    Ok(())
}
