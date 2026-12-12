// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![no_std]

pub fn prefix(input: &[u8], count: usize) -> Option<&[u8]> {
    input.get(..count)
}

pub struct Finder {
    needle: u8,
    hits: core::cell::Cell<usize>,
}

pub fn finder(needle: u8) -> Finder {
    Finder {
        needle,
        hits: core::cell::Cell::new(0),
    }
}

pub fn locate(finder: &Finder, bytes: &[u8]) -> Option<usize> {
    let index = bytes.iter().position(|&byte| byte == finder.needle)?;
    finder.hits.set(finder.hits.get().saturating_add(1));
    Some(index)
}

pub fn hit_count(finder: &Finder) -> usize {
    finder.hits.get()
}
