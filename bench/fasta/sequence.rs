// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
use std::io::{self, Write};

const ALU: &[u8] = concat!(
    "GGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGG",
    "GAGGCCGAGGCGGGCGGATCACCTGAGGTCAGGAGTTCGAGA",
    "CCAGCCTGGCCAACATGGTGAAACCCCGTCTCTACTAAAAAT",
    "ACAAAAATTAGCCGGGCGTGGTGGCGCGCGCCTGTAATCCCA",
    "GCTACTCGGGAGGCTGAGGCAGGAGAATCGCTTGAACCCGGG",
    "AGGCGGAGGTTGCAGTGAGCCGAGATCGCGCCACTGCACTCC",
    "AGCCTGGGCGACAGAGCGAGACTCCGTCTCAAAAA"
)
.as_bytes();
const LETTERS: &[u8] = b"acgtBDHKMNRSVWY";
pub const MODULUS: u32 = 139968;

pub struct Distribution([f64; 15]);

impl Distribution {
    pub fn select(&self, seed: u32) -> u8 {
        let r = f64::from(seed) / f64::from(MODULUS);
        // Scan cumulative probabilities in order. The first four comparisons
        // are independent and cover every draw from the second distribution.
        let common = self.0[..4].iter().filter(|&&p| r >= p).count();
        if common < 4 {
            LETTERS[common]
        } else {
            LETTERS[4 + self.0[4..14].iter().take_while(|&&p| r >= p).count()]
        }
    }
}

pub fn run<F: Fn(u32) -> u8>(prepare: impl Fn(Distribution) -> F) -> io::Result<()> {
    let mut input = String::new();
    io::stdin().read_line(&mut input)?;
    let n: usize = input.trim().parse().unwrap();
    let mut out = io::BufWriter::with_capacity(128 << 10, io::stdout().lock());
    writeln!(out, ">ONE Homo sapiens alu")?;
    let mut repeated = ALU.to_vec();
    repeated.extend_from_slice(&ALU[..60]);
    let mut line = [b'\n'; 61];
    let mut pos = 0;
    for start in (0..2 * n).step_by(60) {
        let width = (2 * n - start).min(60);
        out.write_all(&repeated[pos..pos + width])?;
        out.write_all(b"\n")?;
        pos = (pos + width) % ALU.len();
    }
    let mut seed = 42;
    let mut random = |len: usize, label: &str, first: [f64; 4]| -> io::Result<()> {
        writeln!(out, "{label}")?;
        let mut total = 0.;
        let cdf = Distribution(std::array::from_fn(|i| {
            total += first.get(i).copied().unwrap_or(0.02);
            total
        }));
        let select = prepare(cdf);
        for start in (0..len).step_by(60) {
            let width = (len - start).min(60);
            for byte in &mut line[..width] {
                seed = (seed * 3877 + 29573) % MODULUS;
                *byte = select(seed);
            }
            line[width] = b'\n';
            out.write_all(&line[..=width])?;
        }
        Ok(())
    };
    random(3 * n, ">TWO IUB ambiguity codes", [0.27, 0.12, 0.12, 0.27])?;
    random(
        5 * n,
        ">THREE Homo sapiens frequency",
        [
            0.3029549426680,
            0.1979883004921,
            0.1975473066391,
            0.3015094502008,
        ],
    )?;
    out.flush()
}
