// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![no_std]

pub fn first_zero(bytes: &[u8]) -> Option<usize> {
    memchr::memchr(0, bytes)
}
