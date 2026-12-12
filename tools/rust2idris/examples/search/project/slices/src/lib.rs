// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![no_std]

pub fn prefix(input: &[u8], count: usize) -> Option<&[u8]> {
    input.get(..count)
}
