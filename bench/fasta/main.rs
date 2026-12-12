// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
mod sequence;

fn main() -> std::io::Result<()> {
    sequence::run(|distribution| move |seed| distribution.select(seed))
}
