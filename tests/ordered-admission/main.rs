// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// External hooks count effects around the actual shard implementation.
use idris_rt_shard as shard;

use std::{
    cell::UnsafeCell,
    ffi::c_void,
    ptr::{null, null_mut},
    sync::atomic::{AtomicUsize, Ordering::SeqCst},
};

type Handle = *mut c_void;
type Start = extern "C" fn(Handle) -> Handle;

unsafe extern "C" {
    fn idris_rt_ordered_open(slot: *mut Handle, entry: Option<Start>, grant: u32, width: u32, greatest: u32);
    fn idris_rt_ordered_address(slot: *const Handle, width: u32, family: u32, capture: *const u64, home: u32, value: u64) -> Handle;
    fn idris_rt_ordered_map(slot: *const Handle, width: u32, family: u32, capture: *const u64,
        input: *const Node, nil: *const Node, tail: usize, end: *mut Node, size: usize,
        link: usize, item: usize, record: usize, additional: u32) -> Handle;
    fn idris_rt_ordered_attach(arg: Handle) -> Handle;
    fn idris_rt_ordered_next(r: Handle) -> Handle;
    fn idris_rt_ordered_leave(r: Handle);
    fn idris_rt_addressed_finish(r: Handle) -> u64;
    fn idris_rt_ordered_adopt(r: Handle) -> *mut Node;
    fn idris_rt_ordered_close(slot: *mut Handle);
}

#[repr(C)]
struct Node { header: u64, item: u64, next: *mut Node }
#[repr(C)]
struct Interval { bias: *const u64, first: *const Node, stop: *const Node, head: *mut Node, family: u32 }
#[repr(C)]
struct Address { bias: *const u64, input: u64, stop: u64, result: u64, family: u32 }

#[path = "../../runtime/rust/reactor/native/activity.rs"]
mod activity;
thread_local! { static ACTIVE: UnsafeCell<activity::Activity> = UnsafeCell::default(); }
static LIVE: AtomicUsize = AtomicUsize::new(0);
static ENTRIES: AtomicUsize = AtomicUsize::new(0);
static MULTI: AtomicUsize = AtomicUsize::new(0);
static ATTACH: AtomicUsize = AtomicUsize::new(0);
static DETACH: AtomicUsize = AtomicUsize::new(0);
static LEAVES: AtomicUsize = AtomicUsize::new(0);
static CALLS: AtomicUsize = AtomicUsize::new(0);
static CELLS: AtomicUsize = AtomicUsize::new(0);
static STACK: AtomicUsize = AtomicUsize::new(0);
static PROBES: AtomicUsize = AtomicUsize::new(0);

fn counts() {
    println!("multi={} entries={} attach={} detach={} leaves={} calls={} cells={} live={}",
        MULTI.load(SeqCst), ENTRIES.load(SeqCst), ATTACH.load(SeqCst), DETACH.load(SeqCst),
        LEAVES.load(SeqCst), CALLS.load(SeqCst), CELLS.load(SeqCst), LIVE.load(SeqCst));
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_activity() -> *mut activity::Activity {
    PROBES.fetch_add(1, SeqCst);
    ACTIVE.with(UnsafeCell::get)
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_reactor_attach() -> i32 {
    ATTACH.fetch_add(1, SeqCst);
    if std::env::args().nth(1).unwrap() == "deny-attach" { libc::ENOMEM } else { 0 }
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_shard_detach() {
    DETACH.fetch_add(1, SeqCst);
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_enter_multi() {
    MULTI.fetch_add(1, SeqCst);
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_domain_stack() -> u64 {
    STACK.load(SeqCst) as u64
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_domain_refused(reason: *const u8, len: usize, errno: i32) -> ! {
    let text = unsafe { std::slice::from_raw_parts(reason, len) };
    println!("refused {} errno={errno}", std::str::from_utf8(text).unwrap());
    counts();
    std::process::exit(1)
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_out_of_memory() -> ! {
    println!("oom");
    counts();
    std::process::exit(111)
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_allocate(bytes: usize) -> Handle {
    LIVE.fetch_add(1, SeqCst);
    let p = unsafe { libc::malloc(bytes) };
    if p.is_null() { idris_rt_out_of_memory() }
    p
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_cell(bytes: i64) -> Handle {
    CELLS.fetch_add(1, SeqCst);
    idris_rt_allocate(usize::try_from(bytes).unwrap())
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_release(base: Handle) {
    LIVE.fetch_sub(1, SeqCst);
    unsafe { libc::free(base) }
}

fn drain(r: Handle, is_worker: bool) {
    unsafe {
        loop {
            let task = idris_rt_ordered_next(r);
            if task.is_null() { return }
            match (*task.cast::<Interval>()).family {
                7 => {
                    let a = &mut *task.cast::<Address>();
                    // A primary home must also have a nonzero, live task.
                    assert!(ACTIVE.with(|s| (*s.get()).task != 0));
                    assert_eq!(is_worker, a.input != 30);
                    CALLS.fetch_add(1, SeqCst);
                    a.result = a.input + *a.bias;
                }
                8 => {
                    let p = &*task.cast::<Interval>();
                    let (mut x, mut y) = (p.first, p.head);
                    while x != p.stop {
                        CALLS.fetch_add(1, SeqCst);
                        (*y).item = (*x).item + *p.bias;
                        x = (*x).next;
                        y = (*y).next;
                    }
                }
                _ => panic!("unexpected family"),
            }
        }
    }
}

extern "C" fn worker(arg: Handle) -> Handle {
    ENTRIES.fetch_add(1, SeqCst);
    unsafe {
        let r = idris_rt_ordered_attach(arg);
        drain(r, true);
        idris_rt_ordered_leave(r);
    }
    LEAVES.fetch_add(1, SeqCst);
    null_mut()
}

fn address(slot: &Handle, width: u32, home: u32) {
    let bias = 7u64;
    unsafe {
        let r = idris_rt_ordered_address(slot, width, 7, &bias, home, 30 + u64::from(home));
        drain(r, false);
        let result = idris_rt_addressed_finish(r);
        assert_eq!(result, 37 + u64::from(home));
        println!("address home={home} result={result}");
    }
}

fn map(slot: &Handle, width: u32, len: usize, additional: u32) {
    let bias = 7u64;
    let mut input: Vec<_> = (0..len)
        .map(|i| Node { header: 1, item: i as u64 * 3, next: null_mut() }).collect();
    let mut first = null_mut();
    for node in input.iter_mut().rev() {
        node.next = first;
        first = node;
    }
    let before = PROBES.load(SeqCst);
    unsafe {
        let r = idris_rt_ordered_map(slot, width, 8, &bias, first, null(), 16, null_mut(), 24, 16, 8, 0, additional);
        drain(r, false);
        let mut y = idris_rt_ordered_adopt(r);
        for i in 0..len {
            assert!(!y.is_null());
            assert_eq!((*y).item, 7 + 3 * i as u64);
            let next = (*y).next;
            idris_rt_release(y.cast());
            y = next;
        }
        assert!(y.is_null());
        // Width one has no unrelated worker. The only dispatcher has
        // to enter the pull path even for a single nonempty piece.
        if len > 0 && width == 1 { assert!(PROBES.load(SeqCst) > before); }
    }
    println!("map rows={len} additional={additional}");
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap();
    let mut number = || args.next().unwrap().parse::<u32>().unwrap();
    let (grant, width, greatest) = (number(), number(), number());
    println!("input {mode} grant={grant} width={width} greatest={greatest}");
    STACK.store(match mode.as_str() {
        "deny-stack" => usize::MAX,
        "zero-stack" => 0,
        _ => 1024 * 1024,
    }, SeqCst);
    let mut slot = null_mut();
    match mode.as_str() {
        "raw" => unsafe {
            let zero = shard::Request::default();
            assert!(shard::budget(zero).is_err());
            let capacity = shard::idris_rt_tool_budget(0);
            assert!(capacity.available > 0 && capacity.admitted == 0);
            assert_eq!(shard::idris_rt_tool_budget(1).admitted, 1);
            for req in [null(), &zero] {
                let mut report = shard::Admission::default();
                assert!(shard::idris_rt_shard_admit(req, null(), &mut report).is_null());
                assert_eq!((report.refusal, report.admitted), (4, 0));
                assert!(shard::idris_rt_shard_domain(req, null(), &mut report, Some(worker)).is_null());
                assert_eq!((report.refusal, report.admitted), (4, 0));
            }
            let invalid = shard::Request { workers: 1, reserved: 1, ..zero };
            assert!(matches!(shard::budget(invalid), Err(a) if a.refusal == 12 && a.admitted == 0));
            for n in [0, u32::MAX] { assert!(shard::idris_rt_shard_host_open(n).is_null()); }
            counts();
            return
        }
        "owner" => {
            let add = |x| x + 7u64;
            println!("owner result={}", add(30));
            counts();
            return
        }
        "missing-address" => address(&slot, width, 0),
        "missing-map" => map(&slot, width, greatest as usize, 0),
        _ => (),
    }
    let entry = if mode == "no-entry" { None } else { Some(worker as Start) };
    unsafe {
        let dst = if mode == "no-slot" { null_mut() } else { &raw mut slot };
        idris_rt_ordered_open(dst, entry, grant, width, greatest);
        assert!(!slot.is_null());
        println!("opened");
        if mode == "duplicate" { idris_rt_ordered_open(dst, entry, grant, width, greatest); }
        match mode.as_str() {
            "bad-call" => address(&slot, number(), number()),
            "bad-map" => map(&slot, number(), number() as usize, 0),
            "after-close" | "double-close" => (),
            _ => {
                // Any refusal above must prevent this entry effect.
                println!("body");
                address(&slot, width, 0);
                if greatest == 1 { address(&slot, width, 1); }
                for (n, k) in [(0, 0), (1, 0), (5, 4), (5, 1), (5, 0)] {
                    map(&slot, width, n, k);
                }
                address(&slot, width, 0);
            }
        }
        idris_rt_ordered_close(dst);
        assert!(slot.is_null());
        println!("closed");
        if mode == "after-close" { address(&slot, width, 0); }
        if mode == "double-close" { idris_rt_ordered_close(dst); }
    }
    counts();
}
