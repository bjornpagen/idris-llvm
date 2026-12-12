// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![no_std]

pub fn first_zero(bytes: &[u8], count: usize) -> Option<usize> {
    memchr::memchr(0, byte_windows::prefix(bytes, count)?)
}
