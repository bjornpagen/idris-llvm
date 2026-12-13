// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! ThinLTO fingerprints. Each bitcode file starts at the same environment
//! seed. Only the final four-word reduction depends on job order.

use crate::platform::{Access, children::File};
use alloc::{string::String, vec};
use core::fmt::{self, Write};
#[derive(Clone, Copy)]
pub struct Hash([u32; 4]);

impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [a, b, c, d] = self.0;
        write!(f, "{a:08x}{b:08x}{c:08x}{d:08x}")
    }
}

impl Hash {
    pub fn parse(text: &str) -> Result<Self, &'static str> {
        const BAD: &str = "invalid cache seed";
        if text.len() != 32 || !text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(BAD);
        }
        let mut words = [0; 4];
        for (i, word) in words.iter_mut().enumerate() {
            *word = u32::from_str_radix(&text[8 * i..8 * i + 8], 16).map_err(|_| BAD)?;
        }
        Ok(Self(words))
    }

    fn word(self, w: u32) -> Self {
        let [a, b, c, d] = self.0;
        let a = (a ^ w).wrapping_mul(2654435761);
        let b = (b ^ w.wrapping_add(a)).wrapping_mul(2246822519);
        let c = (c ^ (a >> 13)).wrapping_mul(3266489917);
        let d = (d ^ (b >> 17)).wrapping_mul(668265263);
        Self([a ^ (d >> 11), b ^ (c >> 7), c ^ (b >> 5), d ^ (a >> 15)])
    }

    pub fn file(self, path: &str) -> Result<Self, i32> {
        let file = File::open(Access::Read, path)?;
        let mut left = file.len()?;
        // The length word wraps at 32 bits. The read count must not.
        let [mut a, mut b, mut c, mut d] = self.word(left as u32).0;
        let mut buf = vec![0; 64 * 1024];
        while left != 0 {
            // Fill a multiple of 16 even across short reads. Only EOF can
            // switch from the four-lane mix to the byte tail.
            let n = left.min(buf.len());
            file.fill(&mut buf[..n])?;
            left -= n;
            let (blocks, tail) = buf[..n].as_chunks::<16>();
            for &block in blocks {
                let w = u128::from_le_bytes(block);
                let x = (a ^ w as u32).wrapping_mul(2654435761);
                let y = (b ^ (w >> 32) as u32).wrapping_mul(2246822519);
                let z = (c ^ (w >> 64) as u32).wrapping_mul(3266489917);
                let t = (d ^ (w >> 96) as u32).wrapping_mul(668265263);
                a = x ^ (y >> 13);
                b = y ^ (z >> 17);
                c = z ^ (t >> 5);
                d = t ^ (x >> 11);
            }
            for &byte in tail {
                let w = u32::from(byte);
                a = (a ^ w).wrapping_mul(16777619);
                b = (b ^ w.wrapping_add(a)).wrapping_mul(2246822519);
                c ^= a;
                d ^= b;
            }
        }
        Ok(Self([a, b, c, d]))
    }

    pub fn report(self, hashes: &[Self]) -> String {
        let whole = hashes
            .iter()
            .fold(self, |acc, hash| hash.0.into_iter().fold(acc, Self::word));
        let mut out = alloc::format!("{self}\n{whole}\n");
        for hash in hashes {
            let _ = writeln!(out, "{hash}");
        }
        out
    }
}
