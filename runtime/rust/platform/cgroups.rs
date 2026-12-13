// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Read memory limits before the allocator starts. A cgroup v2 limit
//! includes the strictest ancestor. Swap only counts when the controller
//! accounts for it, and cannot exceed the host's own swap.

use super::{PAGE, read_some};
use core::ffi::{CStr, c_char};

#[path = "cgroup_paths.rs"]
mod paths;
use paths::{Group, Path, find_group};

const NONE: usize = usize::MAX;

impl Path {
    fn bytes(&self, name: &[u8]) -> Option<usize> {
        // Twenty decimal digits, an optional newline, and room to see EOF.
        parse(self.read_item(name, &mut [0; 22])?)
    }
}

fn parse(mut value: &[u8]) -> Option<usize> {
    while let [rest @ .., b' ' | b'\n'] = value {
        value = rest;
    }
    if value == b"max" {
        return Some(NONE);
    }
    if value.is_empty() {
        return None;
    }
    let mut n = 0usize;
    for &digit in value {
        if !digit.is_ascii_digit() {
            return None;
        }
        n = n.saturating_mul(10).saturating_add((digit - b'0') as usize);
    }
    Some(n)
}

fn field<'a>(text: &'a [u8], name: &[u8]) -> Option<&'a [u8]> {
    text.split(|&b| b == b'\n')
        .find_map(|line| line.strip_prefix(name))
}

fn system_swap(root: &[u8]) -> Option<usize> {
    let mut buffer = [0; PAGE];
    let text = Path::join(root, b"/proc/meminfo")?
        .open()?
        .small(&mut buffer)?;
    let mut value = field(text, b"SwapTotal:")?.strip_suffix(b" kB")?;
    while let [b' ', rest @ ..] = value {
        value = rest;
    }
    Some(parse(value)?.saturating_mul(1024))
}

fn v2(root: &[u8], leaf: Path) -> usize {
    let mut at = leaf;
    let mut limit = NONE;
    let mut swap = None;
    loop {
        limit = limit.min(at.bytes(b"/memory.max").unwrap_or(NONE));
        if let Some(n) = at.bytes(b"/memory.swap.max") {
            swap = Some(n.min(swap.unwrap_or(NONE)));
        }
        if !at.parent() {
            break;
        }
    }
    if limit == NONE {
        return NONE;
    }
    let swap = swap.map_or(0, |n| n.min(system_swap(root).unwrap_or(0)));
    let current = leaf.bytes(b"/memory.current").unwrap_or(0);
    let swapped = if swap == 0 {
        0
    } else {
        leaf.bytes(b"/memory.swap.current").unwrap_or(0)
    };
    limit
        .saturating_add(swap)
        .saturating_sub(current.saturating_add(swapped))
}

fn v1(leaf: Path) -> Option<usize> {
    let mut at = leaf;
    at.push(b"/memory.stat")?;
    let mut buffer = [0; PAGE];
    let text = at.open()?.small(&mut buffer)?;
    let finite = |key: &[u8]| parse(field(text, key)?).filter(|&bytes| bytes < 1usize << 62);
    let (limit, used) = if let Some(n) = finite(b"hierarchical_memsw_limit ") {
        (n, leaf.bytes(b"/memory.memsw.usage_in_bytes"))
    } else {
        (
            finite(b"hierarchical_memory_limit ")?,
            leaf.bytes(b"/memory.usage_in_bytes"),
        )
    };
    Some(limit.saturating_sub(used.unwrap_or(0)))
}

pub(crate) unsafe fn cgroup_limit(root: *const c_char) -> usize {
    let root = unsafe { CStr::from_ptr(root) }.to_bytes();
    match find_group(root, b"memory") {
        None => NONE,
        Some(Group::V1(leaf)) => v1(leaf).unwrap_or(NONE),
        Some(Group::V2(leaf)) => v2(root, leaf),
    }
}
