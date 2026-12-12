// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
use std::io::{self, Read, Write};

fn main() -> io::Result<()> {
    let mut complement: [u8; 256] = std::array::from_fn(|i| i as u8);
    for (&a, &b) in b"ACGTUMRWSYKVHDBN".iter().zip(b"TGCAAKYWSRMBDHVN") {
        complement[a as usize] = b;
        complement[a.to_ascii_lowercase() as usize] = b;
    }
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    let mut out = io::BufWriter::with_capacity(128 << 10, io::stdout().lock());
    for record in input.split_mut(|&b| b == b'>').skip(1) {
        let title = record
            .iter()
            .position(|&b| b == b'\n')
            .unwrap_or(record.len());
        out.write_all(b">")?;
        out.write_all(&record[..title])?;
        out.write_all(b"\n")?;
        if title == record.len() {
            continue;
        }
        let seq = &mut record[title + 1..];
        let mut used = 0;
        for i in 0..seq.len() {
            let c = seq[i];
            if c != b'\n' {
                seq[used] = complement[c as usize];
                used += 1;
            }
        }
        seq[..used].reverse();
        for line in seq[..used].chunks(60) {
            out.write_all(line)?;
            out.write_all(b"\n")?;
        }
    }
    out.flush()
}
