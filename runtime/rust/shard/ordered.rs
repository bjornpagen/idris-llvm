// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! The consumer fixes the destination before the first claim. Escaping
//! lists own every output link. A first refusal needs only borrowed
//! cursors and one register per executing shard. Both drain through the
//! same dispatcher before the owner can reclaim the input.

use super::{
    Admission, Hooks, Request, Runtime, Shard, Start, idris_rt_shard_attach,
    idris_rt_shard_domain, idris_rt_shard_primary, idris_rt_shard_publish, idris_rt_shard_pull,
    idris_rt_shard_ready, idris_rt_shard_shutdown,
    idris_rt_shard_submit_all, pull, require,
};
use core::{
    ffi::c_void,
    mem::MaybeUninit,
    num::NonZeroU64,
    ptr::{self, null_mut},
};

unsafe extern "C" {
    fn idris_rt_allocate(bytes: usize) -> *mut u8;
    fn idris_rt_cell(bytes: i64) -> *mut u8;
    fn idris_rt_release(base: *mut u8);
    fn idris_rt_out_of_memory() -> !;
    pub(super) fn idris_rt_reactor_attach() -> i32;
    fn idris_rt_shard_detach();
    fn idris_rt_domain_stack() -> u64;
    fn idris_rt_domain_refused(reason: *const u8, length: usize, error: i32) -> !;
    #[cfg(target_os = "linux")]
    fn idris_rt_domain_affinity(
        rt: *mut c_void,
        enter: Option<unsafe extern "C" fn(*mut c_void) -> i32>,
        leave: Option<unsafe extern "C" fn(*mut c_void) -> i32>,
    );
}

// A subprocess inherits the launching thread's affinity. Lend the original
// mask only for process creation, then immediately reapply the primary pin.
#[cfg(target_os = "linux")]
unsafe extern "C" fn place<const INHERITED: bool>(raw: *mut c_void) -> i32 {
    unsafe { &*raw.cast::<Runtime>() }.lease.as_ref().map_or(0, |lease| lease.place(INHERITED))
}

// The dispatcher reads every payload through a common family offset.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Piece {
    capture: *const u8,
    first: *const u8,
    stop: *const u8,
    head: *mut u8,
    family: u32,
}

// Only the owner grows the index. Publication freezes it until the
// scope retires, so no thief holds a pointer across a relocation.
struct Index<T: Copy> {
    base: *mut T,
    len: usize,
    capacity: usize,
}

impl<T: Copy> Index<T> {
    fn new() -> Self {
        Self { base: null_mut(), len: 0, capacity: 0 }
    }

    fn push(&mut self, item: T) {
        const { assert!(size_of::<T>() > 0 && align_of::<T>() <= align_of::<usize>()) };
        if self.len == self.capacity {
            let limit = isize::MAX as usize / size_of::<T>();
            if self.len == limit {
                unsafe { idris_rt_out_of_memory() }
            }
            self.capacity = (self.capacity * 2).clamp(1, limit);
            unsafe {
                let larger = idris_rt_allocate(self.capacity * size_of::<T>()).cast::<T>();
                if self.len != 0 {
                    larger.copy_from_nonoverlapping(self.base, self.len);
                    idris_rt_release(self.base.cast());
                }
                self.base = larger;
            }
        }
        unsafe { self.base.add(self.len).write(item) };
        self.len += 1;
    }
}

impl<T: Copy> Drop for Index<T> {
    fn drop(&mut self) {
        if !self.base.is_null() {
            unsafe { idris_rt_release(self.base.cast()) }
        }
    }
}

// Only the owner of an admitted scope has an epoch to release. A direct
// leaf is consumed once by the same generated dispatcher as a claimed leaf.
enum Dispatch {
    Direct(*mut Piece),
    Worker(*mut Shard),
    Submitted(*mut Shard, NonZeroU64),
    Drained,
}

impl Dispatch {
    unsafe fn drain(&mut self, destination: &mut Destination) {
        if let Self::Submitted(shard, epoch) = self {
            let minimum = match destination {
                Destination::Ordinal { minimum, .. } => Some(minimum),
                _ => None,
            };
            require(unsafe { pull::retire(*shard, epoch.get(), minimum) });
        }
        *self = Self::Drained;
    }
}

fn admitted(epoch: u64) -> NonZeroU64 {
    NonZeroU64::new(epoch).unwrap_or_else(|| unsafe { idris_rt_out_of_memory() })
}

// Only the caller holds a result and owns the index until adoption.
enum Destination {
    Worker,
    Register(*mut Register),
    List { pieces: Index<Piece>, root: *mut u8 },
    Ordinal { rows: Index<*const u8>, minimum: u64 },
}

pub struct Runner {
    dispatch: Dispatch,
    token: u64,
    destination: Destination,
}

unsafe fn runner(dispatch: Dispatch, destination: Destination) -> *mut Runner {
    unsafe {
        let r = idris_rt_allocate(size_of::<Runner>()).cast::<Runner>();
        r.write(Runner { dispatch, token: 0, destination });
        r
    }
}

// The generated dispatcher must observe the end of its stream, even
// when one local call needed no epoch and no synchronization.
unsafe fn take(r: *mut Runner) -> Destination {
    let Runner { dispatch: Dispatch::Drained, destination, .. } = (unsafe { r.read() })
        else { unsafe { libc::abort() } };
    destination
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_attach(arg: *mut c_void) -> *mut Runner {
    unsafe {
        let shard = idris_rt_shard_attach(arg);
        if shard.is_null() {
            return null_mut();
        }
        // Admission must cover the dispatcher itself. A worker owns this
        // slot from attachment until its thread has left the pull loop.
        let r = &raw mut (*exchange(shard)).runner;
        r.write(Runner {
            dispatch: Dispatch::Worker(shard),
            token: 0,
            destination: Destination::Worker,
        });
        let attached = idris_rt_reactor_attach() == 0;
        if !idris_rt_shard_ready(shard, attached) {
            if attached {
                idris_rt_shard_detach();
            }
            return null_mut();
        }
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_leave(r: *mut Runner) {
    if !r.is_null() {
        unsafe {
            let Destination::Worker = take(r) else { libc::abort() };
            idris_rt_shard_detach();
        }
    }
}

unsafe fn primary(slot: *mut *mut Runtime, entry: Start) -> *mut Shard {
    unsafe {
        if (*slot).is_null() {
            let mut report = Admission::default();
            let hooks = Hooks { stack_bytes: Some(idris_rt_domain_stack), ..Hooks::default() };
            *slot = idris_rt_shard_domain(&Request::default(), &hooks, &mut report, Some(entry));
            if (*slot).is_null() {
                if report.refusal == 6 || report.error == libc::ENOMEM {
                    idris_rt_out_of_memory();
                }
                let why = report.reason();
                idris_rt_domain_refused(why.as_ptr(), why.len(), report.error);
            }
            #[cfg(target_os = "linux")]
            idris_rt_domain_affinity((*slot).cast(), Some(place::<true>), Some(place::<false>));
        }
        let shard = idris_rt_shard_primary(*slot);
        require(!shard.is_null());
        shard
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_close(slot: *mut *mut Runtime) {
    let rt = unsafe { slot.replace(null_mut()) };
    if !rt.is_null() {
        #[cfg(target_os = "linux")]
        unsafe { idris_rt_domain_affinity(null_mut(), None, None) };
        unsafe { idris_rt_shard_shutdown(rt, None, null_mut()) };
    }
}

// The owner reserves the complete result, including each scan's return
// record. The interval borrows these pointers to initialize the payload.
// A scalar returns in a register and requires no record.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_prepare(
    slot: *mut *mut Runtime,
    entry: Start,
    family: u32,
    capture: *const u8,
    mut xs: *const u8,
    nil: *const u8,
    tail: usize,
    end: *mut u8,
    size: usize,
    link: usize,
    item: usize,
    record: usize,
) -> *mut Runner {
    unsafe {
        let slot_fits = |offset: usize| {
            offset >= 8 && offset.is_multiple_of(8) && offset <= size.saturating_sub(8)
        };
        require(size <= i64::MAX as usize && slot_fits(link));
        require(record == 0 || (record <= i64::MAX as usize && item != link && slot_fits(item)));
        let mut root = end;
        let mut next = &raw mut root;
        let mut pieces = Index::new();
        while xs != nil {
            let first = xs;
            let start = next;
            for _ in 0..256 {
                let cell = idris_rt_cell(size as i64);
                if record != 0 {
                    cell.add(item).cast::<*mut u8>().write(idris_rt_cell(record as i64));
                }
                next.write(cell);
                next = cell.add(link).cast();
                xs = xs.add(tail).cast::<*const u8>().read();
                if xs == nil {
                    break;
                }
            }
            pieces.push(Piece {
                capture, first, stop: xs, head: start.read(), family,
            });
        }
        next.write(end);
        // All backing, including the finisher, exists before any claim.
        let count = pieces.len as u64;
        let base = pieces.base;
        let r = runner(Dispatch::Direct(base), Destination::List { pieces, root });
        if count > 1 {
            let shard = primary(slot, entry);
            let epoch = admitted(idris_rt_shard_submit_all(
                shard, count, family, base.expose_provenance() as u64, size_of::<Piece>() as u64,
            ));
            (*r).dispatch = Dispatch::Submitted(shard, epoch);
        }
        r
    }
}

// Returning to the pull loop publishes the just-filled piece. Waiting
// primary and worker shards use the same dispatcher and leaf code.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_next(r: *mut Runner) -> *mut Piece {
    unsafe {
        let Some(r) = r.as_mut() else { return null_mut() };
        let shard = match &mut r.dispatch {
            Dispatch::Direct(piece) => {
                let job = core::mem::replace(piece, null_mut());
                if job.is_null() { r.dispatch = Dispatch::Drained; }
                return job;
            }
            Dispatch::Worker(h) | Dispatch::Submitted(h, _) => *h,
            Dispatch::Drained => return null_mut(),
        };
        if r.token != 0 {
            require(idris_rt_shard_publish(shard, r.token, 0, 0));
            r.token = 0;
        }
        let mut job = MaybeUninit::uninit();
        if !idris_rt_shard_pull(shard, job.as_mut_ptr(), true) {
            r.dispatch.drain(&mut r.destination);
            return null_mut();
        }
        let job = job.assume_init();
        r.token = job.token;
        ptr::with_exposed_provenance_mut(job.input as usize)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_adopt(r: *mut Runner) -> *mut u8 {
    unsafe {
        let Destination::List { pieces, root } = take(r) else { libc::abort() };
        drop(pieces);
        idris_rt_release(r.cast());
        root
    }
}

// A service transports one word. A scan additionally needs its borrowed
// first cell and the shared success word for the entire frozen input.
#[repr(C)]
struct Register {
    capture: *const u8,
    first: u64,
    stop: u64,
    result: u64,
    family: u32,
    cursor: *const u8,
    success: u64,
}

impl Register {
    fn ordinal(capture: *const u8, family: u32, cursor: *const u8, first: u64, stop: u64, success: u64) -> Self {
        Self { capture, first, stop, result: 0, family, cursor, success }
    }

    // The claim supplies the trusted bounds independently of the
    // writable register. An invalid report poisons the entire minimum.
    fn report(&mut self, first: u64, stop: u64, success: u64) -> u64 {
        self.capture = ptr::null();
        self.cursor = ptr::null();
        let result = self.result;
        if result == success || (first < result && result <= stop) { result } else { 0 }
    }
}

const _: () = assert!(
    size_of::<Piece>() == 40
    && align_of::<Piece>() == 8
    && core::mem::offset_of!(Piece, capture) == 0
    && core::mem::offset_of!(Piece, first) == 8
    && core::mem::offset_of!(Piece, stop) == 16
    && core::mem::offset_of!(Piece, head) == 24
    && core::mem::offset_of!(Piece, family) == 32
    && core::mem::offset_of!(Register, capture) == 0
    && core::mem::offset_of!(Register, family) == core::mem::offset_of!(Piece, family)
    && core::mem::offset_of!(Register, first) == 8
    && core::mem::offset_of!(Register, stop) == 16
    && core::mem::offset_of!(Register, result) == 24
    && core::mem::offset_of!(Register, cursor) == 40
    && core::mem::offset_of!(Register, success) == 48
);

// A scan always borrows the executing shard's own register. An addressed
// service borrows the primary's instead.
pub(super) struct Exchange {
    runner: Runner,
    item: Register,
}

unsafe fn exchange(shard: *mut Shard) -> *mut Exchange {
    unsafe { (*(*shard).rt).slot((*shard).id).service.get().cast() }
}

// A worker receives a private copy at first claim. The only writable
// field is its minimum. The shared pointers expire at the final flush.
#[derive(Clone, Copy)]
pub(super) struct Ordinals {
    capture: *const u8,
    rows: *const *const u8,
    pub(super) minimum: u64,
}

impl Ordinals {
    pub(super) fn begin(&self, rt: &Runtime, id: u32, family: u32, first: u64, stop: u64, success: u64) -> u64 {
        unsafe {
            let slot = rt.slot(id).service.get().cast::<Exchange>();
            let item = &raw mut (*slot).item;
            let cursor = self.rows.add(first as usize).read();
            item.write(Register::ordinal(self.capture, family, cursor, first, stop, success));
            item.expose_provenance() as u64
        }
    }

    // A valid report is either global success or the successor of a
    // local failing ordinal. An unwritten or malformed report poisons
    // the reduction, including after a smaller hit. Drain before abort.
    pub(super) fn publish(&mut self, rt: &Runtime, id: u32, first: u64, stop: u64, success: u64) {
        let result = unsafe {
            let slot = rt.slot(id).service.get().cast::<Exchange>();
            (*slot).item.report(first, stop, success)
        };
        self.minimum = self.minimum.min(result);
    }
}

// Physical ordinals start at zero. The index consumes one pointer per
// input cell, so its byte bound also proves that all shifted words fit.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordinal_begin(
    slot: *mut *mut Runtime,
    entry: Start,
    family: u32,
    capture: *const u8,
    mut xs: *const u8,
    nil: *const u8,
    tail: usize,
) -> *mut Runner {
    unsafe {
        require(tail >= 8 && tail.is_multiple_of(8));
        let mut rows = Index::new();
        while xs != nil {
            rows.push(xs);
            xs = xs.add(tail).cast::<*const u8>().read();
        }
        let n = rows.len as u64;
        // Only splittable inputs cross the generated invocation boundary.
        require(n >= 2);
        let ordinals = Ordinals { capture, rows: rows.base, minimum: n + 1 };
        let r = idris_rt_allocate(size_of::<Runner>()).cast::<Runner>();
        let shard = primary(slot, entry);
        let epoch = admitted(pull::submit_ordinals(shard, n, family, ordinals));
        r.write(Runner {
            dispatch: Dispatch::Submitted(shard, epoch),
            token: 0,
            destination: Destination::Ordinal { rows, minimum: 0 },
        });
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordinal_collect(r: *mut Runner) -> u64 {
    unsafe {
        let Destination::Ordinal { rows, minimum } = take(r) else { libc::abort() };
        let success = rows.len as u64 + 1;
        drop(rows);
        idris_rt_release(r.cast());
        require(minimum != 0);
        // Only a retired report may leave the reduction. A hit carries
        // 2*i+1, success carries 2*(N+1). The pointer index bounds N < 2^60.
        2 * minimum - u64::from(minimum != success)
    }
}

// Idris indexes the service state before lending us a register. A logical
// home without a worker keeps this pure computation with the owner. Every
// submitted descriptor still requires its exact, non-transferable home.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_addressed_begin(
    slot: *mut *mut Runtime,
    entry: Start,
    family: u32,
    capture: *const u8,
    home: u32,
    value: u64,
) -> *mut Runner {
    unsafe {
        let shard = primary(slot, entry);
        let exchange = exchange(shard);
        let r = &raw mut (*exchange).runner;
        let item = &raw mut (*exchange).item;
        let dispatch = if home < (*shard).count {
            Dispatch::Submitted(shard, admitted(super::idris_rt_shard_reserve(shard, 1, 0, 0)))
        } else {
            Dispatch::Direct(item.cast())
        };
        item.write(Register { capture, first: value, stop: 0, result: 0, family, cursor: ptr::null(), success: 0 });
        r.write(Runner { dispatch, token: 0, destination: Destination::Register(item) });
        if let Dispatch::Submitted(_, epoch) = (*r).dispatch {
            let descriptor = super::Descriptor {
                token: 0, parent: 0, input: item.expose_provenance() as u64, output: 0,
                family, home, flags: super::pull::LOCAL, group: 0,
            };
            require(super::idris_rt_shard_submit(shard, epoch.get(), &descriptor) != 0);
        }
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_addressed_finish(r: *mut Runner) -> u64 {
    unsafe {
        let Destination::Register(item) = take(r) else { libc::abort() };
        (*item).capture = ptr::null();
        (*item).result
    }
}
