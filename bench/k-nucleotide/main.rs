// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
use std::io::{self, BufRead};

fn code(x: u8) -> usize {
    ((x >> 1) & 3) as usize
}
fn pack(fragment: &str) -> usize {
    fragment.bytes().fold(0, |k, x| k * 4 + code(x))
}

fn read_third() -> io::Result<Vec<u8>> {
    let mut input = io::stdin().lock();
    let mut line = Vec::with_capacity(80);
    let mut seq = Vec::new();
    let mut reading = false;
    while input.read_until(b'\n', &mut line)? != 0 {
        if line.starts_with(b">") {
            if reading {
                break;
            }
            reading = line.starts_with(b">THREE");
        } else if reading {
            seq.extend(
                line.strip_suffix(b"\n")
                    .unwrap_or(&line)
                    .iter()
                    .map(|&x| code(x) as u8),
            );
        }
        line.clear();
    }
    Ok(seq)
}

fn windows(seq: &[u8], k: usize, mut visit: impl FnMut(usize)) {
    if seq.len() < k {
        return;
    }
    let mask = (1usize << (2 * k)) - 1;
    let (start, rest) = seq.split_at(k - 1);
    let mut key = start.iter().fold(0, |key, &b| key * 4 + b as usize);
    for &b in rest {
        key = (key << 2 | b as usize) & mask;
        visit(key);
    }
}

// Short fragments have dense key spaces. A two-bit digit is already
// a perfect hash, so these tables need no stored keys.
fn dense(seq: &[u8], k: usize) -> Vec<usize> {
    let mut counts = vec![0; 1usize << (2 * k)];
    windows(seq, k, |key| counts[key] += 1);
    counts
}

fn frequencies(seq: &[u8], k: usize) {
    let mut rows: Vec<_> = dense(seq, k)
        .into_iter()
        .enumerate()
        .map(|(mut key, n)| {
            let mut letters = vec![0; k];
            for ch in letters.iter_mut().rev() {
                *ch = b"ACTG"[key & 3];
                key >>= 2;
            }
            (std::cmp::Reverse(n), String::from_utf8(letters).unwrap())
        })
        .collect();
    rows.sort_unstable();
    for (std::cmp::Reverse(n), s) in rows {
        println!(
            "{s} {:.3}",
            100. * n as f64 / (seq.len() as f64 + 1. - k as f64)
        );
    }
    println!();
}

#[derive(Clone, Copy, Default)]
struct Slot {
    key: usize,
    count: usize,
}

fn slot(slots: &mut [Slot], key: usize) -> &mut Slot {
    let mask = slots.len() - 1;
    let mut i = (key ^ (key >> 15)) & mask;
    while slots[i].count != 0 && slots[i].key != key {
        i = (i + 1) & mask;
    }
    &mut slots[i]
}

// Grow on the number of distinct fragments, so repeated inputs don't
// require reserving a slot for every single position.
fn sparse(seq: &[u8], k: usize) -> Vec<Slot> {
    let mut slots = vec![Slot::default(); 8192];
    let mut used = 0;
    windows(seq, k, |key| {
        let entry = slot(&mut slots, key);
        if entry.count == 0 {
            entry.key = key;
            used += 1;
        }
        entry.count += 1;
        if used * 2 == slots.len() {
            let mut larger = vec![Slot::default(); slots.len() * 2];
            for &s in &slots {
                if s.count != 0 {
                    *slot(&mut larger, s.key) = s;
                }
            }
            slots = larger;
        }
    });
    slots
}

fn main() -> io::Result<()> {
    let seq = read_third()?;
    frequencies(&seq, 1);
    frequencies(&seq, 2);
    for fragment in [
        "GGT",
        "GGTA",
        "GGTATT",
        "GGTATTTTAATT",
        "GGTATTTTAATTTATAGT",
    ] {
        let k = fragment.len();
        let key = pack(fragment);
        let count = if k <= 6 {
            dense(&seq, k)[key]
        } else {
            slot(&mut sparse(&seq, k), key).count
        };
        println!("{count}\t{fragment}");
    }
    Ok(())
}
