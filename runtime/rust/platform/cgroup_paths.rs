// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Resolve the caller's controller and mount, including namespace remaps.

use super::{PAGE, read_some};

#[derive(Clone, Copy)]
pub(super) struct Path { data: [u8; libc::PATH_MAX as usize], len: usize, floor: usize }

impl Path {
    pub(super) fn join(root: &[u8], name: &[u8]) -> Option<Self> {
        let mut path = Self { data: [0; libc::PATH_MAX as usize], len: 0, floor: 0 };
        path.push(root)?;
        path.push(name)?;
        Some(path)
    }

    pub(super) fn push(&mut self, part: &[u8]) -> Option<()> {
        if part.len() >= self.data.len() - self.len { return None; }
        self.data[self.len..self.len + part.len()].copy_from_slice(part);
        self.len += part.len();
        self.data[self.len] = 0;
        Some(())
    }

    pub(super) fn parent(&mut self) -> bool {
        if self.len <= self.floor { return false; }
        while self.len > self.floor && self.data[self.len - 1] != b'/' { self.len -= 1; }
        while self.len > self.floor && self.data[self.len - 1] == b'/' { self.len -= 1; }
        self.data[self.len] = 0;
        true
    }

    pub(super) fn open(&self) -> Option<File> {
        let fd = unsafe { libc::open(self.data.as_ptr().cast(), libc::O_RDONLY | libc::O_CLOEXEC) };
        (fd >= 0).then_some(File(fd))
    }

    pub(super) fn read_item<'a>(&self, name: &[u8], buf: &'a mut [u8]) -> Option<&'a [u8]> {
        let mut item = *self;
        item.push(name)?;
        item.open()?.small(buf)
    }
}

pub(super) struct File(pub(super) i32);
impl Drop for File { fn drop(&mut self) { unsafe { libc::close(self.0) }; } }

impl File {
    pub(super) fn small<'a>(&self, buffer: &'a mut [u8]) -> Option<&'a [u8]> {
        let mut count = 0;
        while count < buffer.len() {
            let n = unsafe { read_some(self.0, buffer.as_mut_ptr().add(count), buffer.len() - count) }.unwrap_or(0);
            if n == 0 { return buffer.get(..count); }
            count += n;
        }
        None
    }
}

fn has(list: &[u8], controller: &[u8]) -> bool { list.split(|&b| b == b',').any(|w| w == controller) }

pub(super) enum Group { V1(Path), V2(Path) }

fn mount(controller: &[u8], root: &[u8], line: &[u8], unified: &[u8], legacy: &[u8]) -> Option<Group> {
    let mut record = line.split(|&b| b == b' ');
    let (mount_root, point) = (record.nth(3)?, record.next()?);
    record.find(|&part| part == b"-")?;
    let (mut path, v2) = match record.next()? {
        b"cgroup2" if !unified.is_empty() && legacy.is_empty() => (unified, true),
        b"cgroup" if !legacy.is_empty() && has(record.nth(1)?, controller) => (legacy, false),
        _ => return None,
    };
    if mount_root != b"/" { path = path.strip_prefix(mount_root).unwrap_or(path); }
    let mut at = Path::join(root, point)?;
    at.floor = at.len;
    if path != b"/" { at.push(path)?; }
    Some(if v2 { Group::V2(at) } else { Group::V1(at) })
}

pub(super) fn find_group(root: &[u8], controller: &[u8]) -> Option<Group> {
    let mut membership = [0; PAGE];
    let own = Path::join(root, b"/proc/self/cgroup")?.open()?.small(&mut membership)?;
    let (mut unified, mut legacy): (&[u8], &[u8]) = (&[], &[]);
    for line in own.split(|&b| b == b'\n') {
        let mut parts = line.splitn(3, |&b| b == b':');
        match (parts.next(), parts.next(), parts.next()) {
            (Some(b"0"), Some(b""), Some(path)) => unified = path,
            (_, Some(names), Some(path)) if has(names, controller) => legacy = path,
            _ => {}
        }
    }
    if unified.is_empty() && legacy.is_empty() { return None; }
    let mounts = Path::join(root, b"/proc/self/mountinfo")?.open()?;
    let (mut buffer, mut held) = ([0; PAGE], 0);
    loop {
        let n = unsafe { read_some(mounts.0, buffer.as_mut_ptr().add(held), PAGE - held) }.unwrap_or(0);
        if n == 0 { return None; }
        held += n;
        let mut consumed = 0;
        for line in buffer[..held].split_inclusive(|&b| b == b'\n') {
            let Some(line) = line.strip_suffix(b"\n") else { break };
            if let Some(group) = mount(controller, root, line, unified, legacy) { return Some(group); }
            consumed += line.len() + 1;
        }
        if consumed == 0 && held == PAGE { consumed = held; }
        buffer.copy_within(consumed..held, 0);
        held -= consumed;
    }
}
