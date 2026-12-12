// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Read memory limits before the allocator starts. A cgroup v2 limit
//! includes the strictest ancestor. Swap only counts when the controller
//! accounts for it, and cannot exceed the host's own swap.

use super::{PAGE, read_some};
use core::{
    ffi::{CStr, c_char},
    ptr, slice,
};

const NONE: usize = usize::MAX;

#[derive(Clone, Copy)]
struct Path {
    data: [u8; libc::PATH_MAX as usize],
    len: usize,
}

impl Path {
    fn join(root: &[u8], name: &[u8]) -> Option<Self> {
        let mut path = Self {
            data: [0; libc::PATH_MAX as usize],
            len: 0,
        };
        path.push(root)?;
        path.push(name)?;
        Some(path)
    }

    fn push(&mut self, part: &[u8]) -> Option<()> {
        if part.len() >= self.data.len() - self.len {
            return None;
        }
        unsafe {
            ptr::copy_nonoverlapping(
                part.as_ptr(),
                self.data.as_mut_ptr().add(self.len),
                part.len(),
            );
            self.len += part.len();
            *self.data.as_mut_ptr().add(self.len) = 0;
        }
        Some(())
    }

    fn parent(&mut self, floor: usize) -> bool {
        if self.len <= floor {
            return false;
        }
        unsafe {
            let p = self.data.as_mut_ptr();
            while self.len > floor && *p.add(self.len - 1) != b'/' {
                self.len -= 1;
            }
            while self.len > floor && *p.add(self.len - 1) == b'/' {
                self.len -= 1;
            }
            *p.add(self.len) = 0;
        }
        true
    }

    fn open(&self) -> Option<File> {
        let fd = unsafe { libc::open(self.data.as_ptr().cast(), libc::O_RDONLY | libc::O_CLOEXEC) };
        if fd < 0 { None } else { Some(File(fd)) }
    }

    fn bytes(&self, name: &[u8]) -> Option<usize> {
        let mut item = *self;
        item.push(name)?;
        // Twenty decimal digits, an optional newline, and room to see EOF.
        parse(item.open()?.small(&mut [0; 22])?)
    }
}

struct File(i32);

impl Drop for File {
    fn drop(&mut self) {
        unsafe {
            libc::close(self.0);
        }
    }
}

impl File {
    fn read(&self, buffer: &mut [u8], held: usize) -> usize {
        unsafe {
            read_some(self.0, buffer.as_mut_ptr().add(held), buffer.len() - held).unwrap_or(0)
        }
    }

    fn small<'a>(&self, buffer: &'a mut [u8]) -> Option<&'a [u8]> {
        let mut count = 0;
        while count < buffer.len() {
            let n = self.read(buffer, count);
            if n == 0 {
                return buffer.get(..count);
            }
            count += n;
        }
        None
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

fn memory_controller(list: &[u8]) -> bool {
    list.split(|&b| b == b',').any(|word| word == b"memory")
}

enum Group {
    V1(Path),
    V2(Path, usize),
}

fn mount(root: &[u8], line: &[u8], unified: &[u8], memory: &[u8]) -> Option<Group> {
    let mut record = line.split(|&b| b == b' ');
    let mount_root = record.nth(3)?;
    let point = record.next()?;
    record.find(|&part| part == b"-")?;
    let (mut path, v2) = match record.next()? {
        b"cgroup2" if !unified.is_empty() => (unified, true),
        b"cgroup" if !memory.is_empty() && memory_controller(record.nth(1)?) => (memory, false),
        _ => return None,
    };
    if mount_root != b"/" {
        path = path.strip_prefix(mount_root).unwrap_or(path);
    }
    let mut at = Path::join(root, point)?;
    let floor = at.len;
    if path != b"/" {
        at.push(path)?;
    }
    Some(if v2 {
        Group::V2(at, floor)
    } else {
        Group::V1(at)
    })
}

fn find_group(root: &[u8]) -> Option<Group> {
    let mut membership = [0; PAGE];
    let own = Path::join(root, b"/proc/self/cgroup")?
        .open()?
        .small(&mut membership)?;
    let (mut unified, mut memory): (&[u8], &[u8]) = (&[], &[]);
    for line in own.split(|&b| b == b'\n') {
        let mut parts = line.splitn(3, |&b| b == b':');
        match (parts.next(), parts.next(), parts.next()) {
            (Some(b"0"), Some(b""), Some(path)) => unified = path,
            (_, Some(names), Some(path)) if memory_controller(names) => memory = path,
            _ => {}
        }
    }
    if unified.is_empty() && memory.is_empty() {
        return None;
    }
    let mounts = Path::join(root, b"/proc/self/mountinfo")?.open()?;
    let mut buffer = [0; PAGE];
    let mut held = 0;
    loop {
        let n = mounts.read(&mut buffer, held);
        if n == 0 {
            return None;
        }
        held += n;
        let text = unsafe { slice::from_raw_parts(buffer.as_ptr(), held) };
        let mut consumed = 0;
        for line in text.split_inclusive(|&b| b == b'\n') {
            let Some(line) = line.strip_suffix(b"\n") else {
                break;
            };
            if let Some(group) = mount(root, line, unified, memory) {
                return Some(group);
            }
            consumed += line.len() + 1;
        }
        // An incomplete line continues in the next fill.
        if consumed == 0 && held == PAGE {
            consumed = held;
        }
        held -= consumed;
        unsafe {
            let p = buffer.as_mut_ptr();
            ptr::copy(p.add(consumed), p, held);
        }
    }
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

fn v2(root: &[u8], leaf: Path, floor: usize) -> usize {
    let mut at = leaf;
    let mut limit = NONE;
    let mut swap = None;
    loop {
        limit = limit.min(at.bytes(b"/memory.max").unwrap_or(NONE));
        if let Some(n) = at.bytes(b"/memory.swap.max") {
            swap = Some(n.min(swap.unwrap_or(NONE)));
        }
        if !at.parent(floor) {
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
    match find_group(root) {
        None => NONE,
        Some(Group::V1(leaf)) => v1(leaf).unwrap_or(NONE),
        Some(Group::V2(leaf, floor)) => v2(root, leaf, floor),
    }
}
