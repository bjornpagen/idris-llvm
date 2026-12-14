// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! The owner builds the entire result spine alongside the input scan.
//! Each worker fills just the headers and items of its own interval.
//! Links never change after publication. Adoption transfers the root
//! after all writers have relinquished their intervals.

use super::{
    Admission, Hooks, Request, Runtime, Shard, Start, idris_rt_shard_attach,
    idris_rt_shard_domain, idris_rt_shard_primary, idris_rt_shard_publish, idris_rt_shard_pull,
    idris_rt_shard_ready, idris_rt_shard_release, idris_rt_shard_shutdown,
    idris_rt_shard_submit_all, require,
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

// The dispatcher reads both payloads through a common family offset.
#[repr(C)]
pub struct Piece {
    capture: *const u8,
    first: *const u8,
    stop: *const u8,
    head: *mut u8,
    family: u32,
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
    unsafe fn drain(&mut self) {
        if let Self::Submitted(shard, epoch) = self {
            require(unsafe { idris_rt_shard_release(*shard, epoch.get()) });
        }
        *self = Self::Drained;
    }
}

fn admitted(epoch: u64) -> NonZeroU64 {
    NonZeroU64::new(epoch).unwrap_or_else(|| unsafe { idris_rt_out_of_memory() })
}

// Only the caller holds a result. A worker owns a dispatcher but never
// any result storage. A register is resident in the domain; a list owns
// a separate descriptor slab, retired only after all workers drain.
enum Destination {
    Worker,
    Register(*const Addressed),
    List { pieces: *mut Piece, root: *mut u8 },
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
        let mut pieces: *mut Piece = null_mut();
        let mut count = 0usize;
        let mut capacity = 0usize;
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
            if count == capacity {
                // Every full block contains at least 256 distinct links,
                // bounding even a doubled descriptor slab by the input size.
                capacity = (capacity * 2).max(1);
                let larger = idris_rt_allocate(capacity * size_of::<Piece>()).cast::<Piece>();
                if count != 0 {
                    larger.copy_from_nonoverlapping(pieces, count);
                    idris_rt_release(pieces.cast());
                }
                pieces = larger;
            }
            pieces.add(count).write(Piece {
                capture, first, stop: xs, head: start.read(), family,
            });
            count += 1;
        }
        next.write(end);
        // All backing, including the finisher, exists before any claim.
        let r = runner(Dispatch::Direct(pieces), Destination::List { pieces, root });
        if count > 1 {
            let shard = primary(slot, entry);
            let epoch = admitted(idris_rt_shard_submit_all(
                shard, count as u64, family, pieces.expose_provenance() as u64, size_of::<Piece>() as u64,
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
            r.dispatch.drain();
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
        if !pieces.is_null() {
            idris_rt_release(pieces.cast());
        }
        idris_rt_release(r.cast());
        root
    }
}

// The generated dispatcher reads one family tag for all payloads. A
// service leaf transports registers and has no linked destination.
#[repr(C)]
struct Addressed {
    capture: *const u8,
    value: u64,
    _stop: u64,
    result: u64,
    family: u32,
}

const _: () = assert!(
    size_of::<Piece>() == 40
    && align_of::<Piece>() == 8
    && core::mem::offset_of!(Piece, capture) == 0
    && core::mem::offset_of!(Piece, first) == 8
    && core::mem::offset_of!(Piece, stop) == 16
    && core::mem::offset_of!(Piece, head) == 24
    && core::mem::offset_of!(Piece, family) == 32
    && core::mem::offset_of!(Addressed, family) == core::mem::offset_of!(Piece, family)
    && core::mem::offset_of!(Addressed, value) == 8
    && core::mem::offset_of!(Addressed, result) == 24
);

// A secondary uses only the runner. The primary also owns a register
// through completion. Certified leaves cannot reenter the exchange.
pub(super) struct Exchange {
    runner: Runner,
    item: Addressed,
}

unsafe fn exchange(shard: *mut Shard) -> *mut Exchange {
    unsafe { (*(*shard).rt).slot((*shard).id).service.get().cast() }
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
        item.write(Addressed { capture, value, _stop: 0, result: 0, family });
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
        (*item).result
    }
}
