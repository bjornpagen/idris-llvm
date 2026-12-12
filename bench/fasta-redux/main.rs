// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#[path = "../fasta/sequence.rs"]
mod sequence;

fn main() -> std::io::Result<()> {
    sequence::run(|distribution| {
        let table: Vec<_> = (0..sequence::MODULUS)
            .map(|seed| distribution.select(seed))
            .collect();
        move |seed| table[seed as usize]
    })
}
