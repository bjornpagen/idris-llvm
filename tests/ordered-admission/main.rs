// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// External hooks count effects around the actual shard implementation.
use idris_rt_shard as _;

use std::{
    cell::{Cell, UnsafeCell},
    ffi::c_void,
    ptr::{null, null_mut, without_provenance_mut},
    sync::atomic::{AtomicUsize, Ordering::SeqCst},
};

type Handle = *mut c_void;
type Start = extern "C" fn(Handle) -> Handle;

#[repr(C)]
#[derive(Clone, Copy)]
struct OrderedOutcome {
    status: u32,
    errno: i32,
    value: u64,
    runner: Handle,
    executed_home: u32,
    worker_tid: u64,
    reason: *const u8,
    reason_len: usize,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct OrderedCounters {
    homes_executed: u64,
    distinct_threads: u64,
    paid_allocs: u64,
    cleanups: u64,
    accepted_calls: u64,
    denied_calls: u64,
}

unsafe extern "C" {
    fn idris_rt_ordered_open(slot: *mut Handle, entry: Option<Start>, grant: u32, width: u32, greatest: u32) -> OrderedOutcome;
    fn idris_rt_ordered_address(slot: *const Handle, width: u32, family: u32, capture: *const u64, home: u32, value: u64) -> OrderedOutcome;
    fn idris_rt_ordered_map(slot: *const Handle, width: u32, family: u32, capture: *const u64,
        input: *const Node, nil: *const Node, tail: usize, end: *mut Node, size: usize,
        link: usize, item: usize, record: usize, additional: u32) -> OrderedOutcome;
    fn idris_rt_ordered_attach(arg: Handle) -> Handle;
    fn idris_rt_ordered_next(r: Handle) -> Handle;
    fn idris_rt_ordered_leave(r: Handle);
    fn idris_rt_addressed_finish(r: Handle) -> OrderedOutcome;
    fn idris_rt_ordered_adopt(r: Handle) -> *mut Node;
    fn idris_rt_ordered_close(slot: *mut Handle) -> OrderedOutcome;
    fn idris_rt_ordered_counters(out: *mut OrderedCounters);
}

#[repr(C)]
struct Node { header: u64, item: u64, next: *mut Node }
#[repr(C)]
struct Interval { bias: *const u64, first: *const Node, stop: *const Node, head: *mut Node, family: u32 }

#[path = "../../runtime/rust/reactor/native/activity.rs"]
mod activity;
thread_local! {
    static ACTIVE: UnsafeCell<activity::Activity> = UnsafeCell::default();
    // What the owner's first leaf does before its own work.
    static INNER: Cell<Option<Box<dyn FnOnce()>>> = Cell::default();
}
static BIAS: u64 = 7;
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

fn unwrap_outcome(o: OrderedOutcome) -> OrderedOutcome {
    if o.status == 0 {
        return o;
    }
    let text = unsafe { std::slice::from_raw_parts(o.reason, o.reason_len) };
    println!("refused {} errno={}", std::str::from_utf8(text).unwrap(), o.errno);
    counts();
    std::process::exit(1);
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
            if let Some(act) = INNER.take() { act() }
            match (*task.cast::<Interval>()).family {
                7 => {
                    let a = &mut *task.cast::<Interval>();
                    // A primary home must also have a nonzero, live task.
                    assert!(ACTIVE.with(|s| (*s.get()).task != 0));
                    assert_eq!(is_worker, a.first.addr() != 30);
                    CALLS.fetch_add(1, SeqCst);
                    a.head = without_provenance_mut(a.first.addr() + *a.bias as usize);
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

fn ask(slot: &Handle, width: u32, home: u32) -> impl FnOnce() + use<> {
    let o = unwrap_outcome(unsafe { idris_rt_ordered_address(slot, width, 7, &BIAS, home, 30 + u64::from(home)) });
    let r = o.runner;
    drain(r, false);
    move || {
        let done = unwrap_outcome(unsafe { idris_rt_addressed_finish(r) });
        assert_eq!(done.executed_home, home);
        assert_ne!(done.worker_tid, 0);
        let primary_tid = unsafe { libc::pthread_self() } as usize as u64;
        if home == 0 {
            assert_eq!(done.worker_tid, primary_tid);
        } else {
            assert_ne!(done.worker_tid, primary_tid);
        }
        println!("address home={home} result={}", done.value);
    }
}

fn address(slot: &Handle, width: u32, home: u32) { ask(slot, width, home)() }

fn map(slot: &Handle, width: u32, len: usize, additional: u32) {
    let mut input: Vec<_> = (0..len)
        .map(|i| Node { header: 1, item: i as u64 * 3, next: null_mut() }).collect();
    let mut first = null_mut();
    for node in input.iter_mut().rev() {
        node.next = first;
        first = node;
    }
    let before = PROBES.load(SeqCst);
    unsafe {
        let o = unwrap_outcome(idris_rt_ordered_map(slot, width, 8, &BIAS, first, null(), 16, null_mut(), 24, 16, 8, 0, additional));
        let r = o.runner;
        drain(r, false);
        // A drained map no longer holds the domain, adopted or not.
        if len == 5 { address(slot, width, 0); }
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
    let mut slot2 = null_mut();
    match mode.as_str() {
        "missing-address" => address(&slot, width, 0),
        "missing-map" => map(&slot, width, greatest as usize, 0),
        _ => (),
    }
    let entry = if mode == "no-entry" { None } else { Some(worker as Start) };
    unsafe {
        let dst = if mode == "no-slot" { null_mut() } else { &raw mut slot };
        unwrap_outcome(idris_rt_ordered_open(dst, entry, grant, width, greatest));
        assert!(!slot.is_null());
        println!("opened");
        if mode == "duplicate" {
            unwrap_outcome(idris_rt_ordered_open(dst, entry, grant, width, greatest));
        }
        if mode == "duplicate-slot" {
            unwrap_outcome(idris_rt_ordered_open(&raw mut slot2, entry, grant, width, greatest));
        }
        match mode.as_str() {
            "bad-call" => address(&slot, number(), number()),
            "bad-map" => map(&slot, number(), number() as usize, 0),
            "after-close" | "double-close" => (),
            "busy" => {
                let enter = move |n| match n {
                    0 => address(&*dst, width, 0),
                    1 => { unwrap_outcome(idris_rt_ordered_close(dst)); }
                    n => map(&*dst, width, n as usize - 2, 0),
                };
                let (outer, inner) = (number(), number());
                INNER.set(Some(Box::new(move || enter(inner))));
                enter(outer)
            }
            // Every answer outlives later requests and the domain itself.
            "overlap" => {
                let answers = [0, 1, 0].map(|home| ask(&slot, width, home));
                map(&slot, width, 1, 0);
                unwrap_outcome(idris_rt_ordered_close(dst));
                for answer in answers { answer() }
                let mut c = OrderedCounters::default();
                idris_rt_ordered_counters(&raw mut c);
                assert!(c.homes_executed > 0 && c.accepted_calls > 0 && c.cleanups >= 1 && c.distinct_threads >= 2);
                counts();
                return
            }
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
        unwrap_outcome(idris_rt_ordered_close(dst));
        assert!(slot.is_null());
        println!("closed");
        let mut c = OrderedCounters::default();
        idris_rt_ordered_counters(&raw mut c);
        if mode == "one" || mode == "two" {
            assert!(c.homes_executed > 0 && c.accepted_calls > 0 && c.cleanups >= 1);
            if width == 2 { assert!(c.distinct_threads >= 2); }
        }
        if mode == "after-close" { address(&slot, width, 0); }
        if mode == "double-close" { unwrap_outcome(idris_rt_ordered_close(dst)); }
    }
    counts();
}
