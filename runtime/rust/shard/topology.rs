// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Linux placement is a startup lease. Only nested victim ranges survive
//! discovery. Every candidate CPU comes from the opening thread's affinity.

use super::{Mapping, batch::Locality, require};
use core::{ffi::{CStr, c_char}, ptr, slice};

#[path = "../platform/cgroup_paths.rs"]
mod paths;
use paths::{Group, Path};
const PAGE: usize = libc::PATH_MAX as usize;

fn errno() -> i32 {
    unsafe { *libc::__errno_location() }
}

unsafe fn read_some(fd: i32, p: *mut u8, n: usize) -> Result<usize, i32> {
    loop {
        let got = unsafe { libc::read(fd, p.cast(), n) };
        if got >= 0 { return Ok(got as usize); }
        let error = errno();
        if error != libc::EINTR { return Err(error); }
    }
}

fn decimal(input: &[u8]) -> Option<u64> {
    let digits = input.strip_suffix(b"\n").unwrap_or(input);
    if digits.is_empty() { return None; }
    digits.iter().try_fold(0u64, |n, &b| {
        if !b.is_ascii_digit() { return None; }
        n.checked_mul(10)?.checked_add(u64::from(b - b'0'))
    })
}

fn rate(path: &Path, unified: bool) -> Option<(u64, u64)> {
    let mut buf = [0; 48];
    let (budget, period) = if unified {
        let row = path.read_item(b"/cpu.max", &mut buf)?;
        let mut words = row.split(|&c| c == b' ');
        (decimal(words.next()?)?, decimal(words.next()?)?)
    } else {
        let q = decimal(path.read_item(b"/cpu.cfs_quota_us", &mut buf)?)?;
        (q, decimal(path.read_item(b"/cpu.cfs_period_us", &mut buf)?)?)
    };
    (period > 0).then_some((budget, period))
}

pub(super) fn quota() -> (u64, u64) {
    let (mut at, unified) = match paths::find_group(b"", b"cpu") {
        None => return (0, 0),
        Some(Group::V1(path)) => (path, false),
        Some(Group::V2(path)) => (path, true),
    };
    let mut best = (0u64, 0u64);
    loop {
        if let Some((q, p)) = rate(&at, unified) {
            if best.1 == 0 || u128::from(q) * u128::from(best.1) < u128::from(best.0) * u128::from(p) {
                best = (q, p);
            }
        }
        if !at.parent() { return best; }
    }
}

fn contains(mask: &[u64], cpu: u32) -> bool {
    mask.get(cpu as usize / 64).is_some_and(|bits| bits & (1 << (cpu % 64)) != 0)
}

fn include(mask: &mut [u64], cpu: u32) {
    if let Some(bits) = mask.get_mut(cpu as usize / 64) {
        *bits |= 1 << (cpu % 64);
    }
}

fn first(mask: &[u64], preferred: u32) -> Option<u32> {
    if contains(mask, preferred) { return Some(preferred); }
    mask.iter().position(|&w| w != 0).and_then(|i| {
        Some(i as u32 * 64 + mask.get(i)?.trailing_zeros())
    })
}

fn remove(mask: &mut [u64], used: &[u64]) {
    for (word, taken) in mask.iter_mut().zip(used) {
        *word &= !taken;
    }
}

// Read a complete sysfs CPU list before subtracting anything. A short read,
// malformed range or hot-unplug must not discard an unrelated permitted CPU.
fn read_list(fd: libc::c_int, mask: &mut [u64]) -> bool {
    let mut bytes = [0u8; 64];
    let (mut start, mut value) = (None, None);
    loop {
        let n = unsafe { libc::read(fd, bytes.as_mut_ptr().cast(), bytes.len()) };
        if n < 0 && unsafe { *libc::__errno_location() } == libc::EINTR {
            continue;
        }
        if n <= 0 {
            return false;
        }
        let Some(chunk) = bytes.get(..n as usize) else {
            return false;
        };
        for &ch in chunk {
            if ch.is_ascii_digit() {
                let cpu = value.unwrap_or(0) * 10 + usize::from(ch - b'0');
                if cpu >= mask.len() * 64 {
                    return false;
                }
                value = Some(cpu);
                continue;
            }
            let Some(end) = value.take() else {
                return false;
            };
            match ch {
                b'-' if start.is_none() => start = Some(end),
                b',' | b'\n' => {
                    let first = start.take().unwrap_or(end);
                    if first > end {
                        return false;
                    }
                    for cpu in first..=end {
                        let Some(bits) = mask.get_mut(cpu / 64) else {
                            return false;
                        };
                        *bits |= 1 << (cpu % 64);
                    }
                    if ch == b'\n' {
                        return true;
                    }
                }
                _ => return false,
            }
        }
    }
}

type Name = [u8; b"/sys/devices/system/cpu/cpu4294967295/cache/index4294967295/shared_cpu_list\0".len()];

fn name(cpu: u32, field: &CStr, index: u32) -> Option<Name> {
    let mut path = [0u8; size_of::<Name>()];
    // Each format is a static sysfs leaf, with CPU and optionally an index.
    let n = unsafe {
        libc::snprintf(path.as_mut_ptr().cast(), path.len(), field.as_ptr(), cpu, index)
    };
    (n > 0 && (n as usize) < path.len()).then_some(path)
}

struct File(i32);
impl Drop for File {
    fn drop(&mut self) { unsafe { libc::close(self.0); } }
}

impl File {
    fn open(cpu: u32, field: &CStr, index: u32) -> Option<Self> {
        let path = name(cpu, field, index)?;
        let fd = unsafe { libc::open(path.as_ptr().cast(), libc::O_RDONLY | libc::O_CLOEXEC) };
        (fd >= 0).then_some(Self(fd))
    }
    fn small<'a>(&self, buf: &'a mut [u8]) -> Option<&'a [u8]> {
        let n = unsafe { read_some(self.0, buf.as_mut_ptr(), buf.len()) }.ok()?;
        buf.get(..n)?.strip_suffix(b"\n")
    }
}

fn list(cpu: u32, field: &CStr, index: u32, mask: &mut [u64]) -> bool {
    let Some(file) = File::open(cpu, field, index) else { return false };
    mask.fill(0);
    read_list(file.0, mask) && contains(mask, cpu)
}

fn core_cpus(cpu: u32, mask: &mut [u64]) -> bool {
    list(cpu, c"/sys/devices/system/cpu/cpu%u/topology/core_cpus_list", 0, mask)
        || list(cpu, c"/sys/devices/system/cpu/cpu%u/topology/thread_siblings_list", 0, mask)
}

// Disabled cache leaves can leave gaps in the index sequence.
fn indices(cpu: u32, path: &CStr, prefix: &[u8], mut visit: impl FnMut(u32)) {
    let Some(path) = name(cpu, path, 0) else { return };
    let dir = unsafe { libc::opendir(path.as_ptr().cast::<c_char>()) };
    if dir.is_null() { return; }
    while let Some(entry) = unsafe { libc::readdir(dir).as_ref() } {
        let key = unsafe { CStr::from_ptr(entry.d_name.as_ptr()) }.to_bytes();
        if let Some(n) = key.strip_prefix(prefix).and_then(decimal).and_then(|n| u32::try_from(n).ok()) {
            visit(n);
        }
    }
    unsafe { libc::closedir(dir); }
}

enum Level { Package, Node, Cache }

fn group(cpu: u32, level: Level, parent: &[u64], mask: &mut [u64]) {
    let known = match level {
        Level::Package => {
            list(cpu, c"/sys/devices/system/cpu/cpu%u/topology/package_cpus_list", 0, mask)
                || list(cpu, c"/sys/devices/system/cpu/cpu%u/topology/core_siblings_list", 0, mask)
        }
        Level::Node => {
            let mut found = false;
            indices(cpu, c"/sys/devices/system/cpu/cpu%u", b"node", |i| {
                if !found { found = list(cpu, c"/sys/devices/system/cpu/cpu%u/node%u/cpulist", i, mask); }
            });
            found
        }
        Level::Cache => {
            let mut best = None;
            indices(cpu, c"/sys/devices/system/cpu/cpu%u/cache", b"index", |i| {
                let mut buf = [0; 24];
                let level = File::open(cpu, c"/sys/devices/system/cpu/cpu%u/cache/index%u/level", i)
                    .and_then(|file| decimal(file.small(&mut buf)?));
                let kind = File::open(cpu, c"/sys/devices/system/cpu/cpu%u/cache/index%u/type", i);
                if let (Some(depth), Some(file)) = (level, kind) {
                    if matches!(file.small(&mut buf), Some(b"Unified" | b"Data")) {
                        best = best.max(Some((depth, i)));
                    }
                }
            });
            best.is_some_and(|(_, i)| list(cpu,
                c"/sys/devices/system/cpu/cpu%u/cache/index%u/shared_cpu_list", i, mask))
        }
    };
    // Missing locality collapses this ring into its parent. Intersect even
    // successful reads with the unclaimed part of the enclosing group.
    for (w, allowed) in mask.iter_mut().zip(parent) {
        *w = if known { *w & allowed } else { *allowed };
    }
}

fn representatives(pending: &mut [u64], seen: &mut [u64], reps: &mut [u64], current: u32) -> bool {
    for i in 0..pending.len() {
        let mut candidates = pending[i];
        while candidates != 0 {
            let cpu = i as u32 * 64 + candidates.trailing_zeros();
            candidates &= candidates - 1;
            // A later sibling can resolve a missing row. Ownership is
            // decided only after the entire sibling list has been read.
            if core_cpus(cpu, seen) {
                let chosen = if contains(pending, current) && contains(seen, current) { current } else { cpu };
                include(reps, chosen);
                remove(pending, seen);
                candidates &= pending[i];
            }
        }
    }
    let mut verified = true;
    for (output, extra) in reps.iter_mut().zip(pending) {
        verified &= *extra == 0;
        *output |= *extra;
    }
    verified
}

struct Place {
    cpu: u32,
    locality: Locality,
}

pub(super) struct Placement {
    original: Option<Mapping>,
    plan: Mapping,
    bytes: usize,
    count: u32,
    known: bool,
}

fn affinity() -> Option<Mapping> {
    let mut bytes = size_of::<libc::cpu_set_t>();
    while bytes <= (u32::MAX as usize + 1) / 8 {
        // Keep the inherited mask and a primary singleton together. The
        // child launch path can switch between them without allocating.
        let map = Mapping::new(2 * bytes)?;
        if unsafe { libc::sched_getaffinity(0, bytes, map.base.as_ptr().cast()) } == 0 {
            return Some(map);
        }
        if errno() != libc::EINVAL { break; }
        bytes *= 2;
    }
    None
}

impl Placement {
    pub(super) fn discover() -> Option<Self> {
        let original = affinity()?;
        let bytes = original.bytes / 2;
        let scratch = Mapping::new(5 * bytes)?;
        let words = bytes / 8;
        require(words > 0);
        let raw = unsafe { slice::from_raw_parts_mut(scratch.base.as_ptr().cast::<u64>(), words * 5) };
        let mut masks = raw.chunks_exact_mut(words);
        let (pending, reps, package, node, cache) = (masks.next()?, masks.next()?, masks.next()?, masks.next()?, masks.next()?);
        unsafe { ptr::copy_nonoverlapping(original.base.as_ptr(), pending.as_mut_ptr().cast(), bytes) };
        let current = unsafe { libc::sched_getcpu() } as u32;
        let verified = representatives(pending, cache, reps, current);
        let count = reps.iter().try_fold(0u32, |n, w| n.checked_add(w.count_ones()))?;
        if count == 0 { return None; }
        let plan = Mapping::new(bytes + count as usize * size_of::<Place>())?;
        let places = unsafe { plan.base.as_ptr().add(bytes).cast::<Place>() };
        let mut next = 0u32;
        while let Some(cpu) = first(reps, current) {
            group(cpu, Level::Package, reps, package);
            remove(reps, package);
            let socket_start = next;
            while let Some(cpu) = first(package, current) {
                group(cpu, Level::Node, package, node);
                remove(package, node);
                let node_start = next;
                while let Some(cpu) = first(node, current) {
                    group(cpu, Level::Cache, node, cache);
                    remove(node, cache);
                    let cache_start = next;
                    while let Some(cpu) = first(cache, current) {
                        let word = cache.get_mut(cpu as usize / 64)?;
                        *word &= !(1 << (cpu % 64));
                        if next == count { return None; }
                        unsafe { places.add(next as usize).write(Place { cpu, locality: Locality::floating(count) }) };
                        next += 1;
                    }
                    for i in cache_start..next {
                        unsafe { (*places.add(i as usize)).locality.cache = cache_start..next; }
                    }
                }
                for i in node_start..next {
                    unsafe { (*places.add(i as usize)).locality.node = node_start..next; }
                }
            }
            for i in socket_start..next {
                unsafe { (*places.add(i as usize)).locality.package = socket_start..next; }
            }
        }
        (next == count).then_some(Self { original: Some(original), plan, bytes, count, known: verified })
    }

    pub(super) fn len(&self) -> u32 { self.count }
    pub(super) fn verified(&self) -> bool { self.known }
    pub(super) fn cpu(&self, i: u32) -> u32 { self.place(i).cpu }

    fn place(&self, i: u32) -> &Place {
        require(i < self.count);
        unsafe { &*self.plan.base.as_ptr().add(self.bytes).cast::<Place>().add(i as usize) }
    }

    pub(super) fn locality(&self, i: u32, count: u32) -> Locality {
        let mut ranges = self.place(i).locality.clone();
        for r in [&mut ranges.cache, &mut ranges.node, &mut ranges.package] {
            r.end = r.end.min(count);
        }
        ranges
    }

    fn mask(&mut self, i: u32) -> *const libc::cpu_set_t {
        let cpu = self.place(i).cpu;
        let bits = unsafe { slice::from_raw_parts_mut(self.plan.base.as_ptr().cast(), self.bytes / 8) };
        bits.fill(0);
        include(bits, cpu);
        bits.as_ptr().cast()
    }

    pub(super) fn bind(&mut self, i: u32, attr: *mut libc::pthread_attr_t) -> Result<(), i32> {
        let status = unsafe { libc::pthread_attr_setaffinity_np(attr, self.bytes, self.mask(i)) };
        if status == 0 { Ok(()) } else { Err(status) }
    }

    pub(super) fn lease(&mut self) -> Result<Lease, i32> {
        let saved = self.original.take().ok_or(libc::EINVAL)?;
        let primary = unsafe { saved.base.as_ptr().add(self.bytes) };
        unsafe { ptr::copy_nonoverlapping(self.mask(0).cast(), primary, self.bytes) };
        if unsafe { libc::sched_setaffinity(0, self.bytes, primary.cast()) } != 0 {
            return Err(errno());
        }
        Ok(Lease { thread: unsafe { libc::pthread_self() }, saved })
    }
}

pub(super) struct Lease {
    thread: libc::pthread_t,
    saved: Mapping,
}

impl Lease {
    pub(super) fn place(&self, inherited: bool) -> i32 {
        if unsafe { libc::pthread_equal(self.thread, libc::pthread_self()) } == 0 {
            return libc::EPERM;
        }
        let bytes = self.saved.bytes / 2;
        let offset = if inherited { 0 } else { bytes };
        let mask = unsafe { self.saved.base.as_ptr().add(offset).cast() };
        if unsafe { libc::sched_setaffinity(0, bytes, mask) } == 0 { 0 } else { errno() }
    }

    pub(super) fn attach(&self, cpu: u32) -> bool {
        let Some(mask) = Mapping::new(self.saved.bytes / 2) else { return false };
        let bits = unsafe { slice::from_raw_parts_mut(mask.base.as_ptr().cast(), mask.bytes / 8) };
        include(bits, cpu);
        unsafe { libc::sched_setaffinity(0, mask.bytes, bits.as_ptr().cast()) == 0 }
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        // A moving cpuset may exclude the entire saved set. Linux has
        // already migrated the thread into its current permitted mask.
        let status = self.place(true);
        require(status == 0 || status == libc::EINVAL);
    }
}
