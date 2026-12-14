// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! An ordered list traversal lends immutable intervals to the same pull
//! domain used for addressed work. Only generated code reads a payload or
//! builds a constructor. Each nonempty result ends at a unique unfilled
//! link. The parent fills those links in source order after publication.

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
    fn idris_rt_release(base: *mut u8);
    fn idris_rt_out_of_memory() -> !;
    fn idris_rt_reactor_attach() -> i32;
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

// Bytes 0..44 are shared with UOp.Emit.LLVM.Ordered.
#[repr(C)]
pub struct Piece {
    capture: *const u8,
    first: *const u8,
    stop: *const u8,
    head: *mut u8,
    hole: *mut *mut u8,
    family: u32,
}

// Only the owner of an admitted scope has an epoch to release. A direct
// leaf is consumed once by the same generated dispatcher as a claimed leaf.
enum Dispatch {
    Direct(*mut Piece),
    Worker(*mut Shard),
    Submitted(*mut Shard, NonZeroU64),
}

impl Dispatch {
    unsafe fn finish(&self) {
        if let Self::Submitted(shard, epoch) = self {
            require(unsafe { idris_rt_shard_release(*shard, epoch.get()) });
        }
    }
}

fn admitted(epoch: u64) -> NonZeroU64 {
    NonZeroU64::new(epoch).unwrap_or_else(|| unsafe { idris_rt_out_of_memory() })
}

pub struct Runner {
    dispatch: Dispatch,
    token: u64,
    pieces: *mut Piece,
    count: usize,
}

unsafe fn runner(dispatch: Dispatch) -> *mut Runner {
    unsafe {
        let r = idris_rt_allocate(size_of::<Runner>()).cast::<Runner>();
        r.write(Runner { dispatch, token: 0, pieces: null_mut(), count: 0 });
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_attach(arg: *mut c_void) -> *mut Runner {
    unsafe {
        let shard = idris_rt_shard_attach(arg);
        if shard.is_null() {
            return null_mut();
        }
        let attached = idris_rt_reactor_attach() == 0;
        if !idris_rt_shard_ready(shard, attached) {
            if attached {
                idris_rt_shard_detach();
            }
            return null_mut();
        }
        runner(Dispatch::Worker(shard))
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_leave(r: *mut Runner) {
    if !r.is_null() {
        unsafe {
            idris_rt_release(r.cast());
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

// The parent retains both inputs. A nonempty piece needs no length:
// stop is the next piece's first cell, or the compiler's exact Nil value.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_begin(
    slot: *mut *mut Runtime,
    entry: Start,
    family: u32,
    capture: *const u8,
    mut xs: *const u8,
    nil: *const u8,
    tail: usize,
) -> *mut Runner {
    unsafe {
        let r = runner(Dispatch::Direct(null_mut()));
        let mut count = 0usize;
        let mut capacity = 0usize;
        // Discover block boundaries in one traversal. Grow only before
        // publication; thereafter every leaf has a stable, indexed output.
        while xs != nil {
            let first = xs;
            for _ in 0..256 {
                xs = xs.add(tail).cast::<*const u8>().read();
                if xs == nil {
                    break;
                }
            }
            if count == capacity {
                // Every full block contains at least 256 distinct links,
                // bounding even a doubled descriptor slab by the input size.
                capacity = (capacity * 2).max(1);
                let pieces = idris_rt_allocate(capacity * size_of::<Piece>()).cast::<Piece>();
                if count != 0 {
                    pieces.copy_from_nonoverlapping((*r).pieces, count);
                    idris_rt_release((*r).pieces.cast());
                }
                (*r).pieces = pieces;
            }
            (*r).pieces.add(count).write(Piece {
                capture, first, stop: xs, head: null_mut(), hole: null_mut(), family,
            });
            count += 1;
        }
        (*r).count = count;
        if count < 2 {
            (*r).dispatch = Dispatch::Direct((*r).pieces);
            return r;
        }
        let shard = primary(slot, entry);
        let epoch = admitted(idris_rt_shard_submit_all(
            shard, count as u64, family, (*r).pieces.expose_provenance() as u64, size_of::<Piece>() as u64,
        ));
        (*r).dispatch = Dispatch::Submitted(shard, epoch);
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
            Dispatch::Direct(piece) => return core::mem::replace(piece, null_mut()),
            Dispatch::Worker(h) | Dispatch::Submitted(h, _) => *h,
        };
        if r.token != 0 {
            require(idris_rt_shard_publish(shard, r.token, 0, 0));
            r.token = 0;
        }
        let mut job = MaybeUninit::uninit();
        if !idris_rt_shard_pull(shard, job.as_mut_ptr(), true) {
            return null_mut();
        }
        let job = job.assume_init();
        r.token = job.token;
        ptr::with_exposed_provenance_mut(job.input as usize)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_finish(r: *mut Runner, nil: *mut u8) -> *mut u8 {
    unsafe {
        (*r).dispatch.finish();
        let mut result = nil;
        let mut link = &raw mut result;
        for i in 0..(*r).count {
            let piece = (*r).pieces.add(i);
            link.write((*piece).head);
            link = (*piece).hole;
        }
        link.write(nil);
        if (*r).count != 0 {
            idris_rt_release((*r).pieces.cast());
        }
        idris_rt_release(r.cast());
        result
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
    _hole: u64,
    family: u32,
}

const _: () = assert!(
    core::mem::offset_of!(Addressed, family) == core::mem::offset_of!(Piece, family)
    && core::mem::offset_of!(Addressed, value) == 8
    && core::mem::offset_of!(Addressed, result) == 24
);

// The primary owns this exchange through completion. The certified
// register leaf cannot call a service or otherwise reenter the exchange.
pub(super) struct Exchange {
    runner: Runner,
    item: Addressed,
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
        let exchange = (*(*slot)).service.get().cast::<Exchange>();
        let r = &raw mut (*exchange).runner;
        let item = &raw mut (*exchange).item;
        let dispatch = if home < (*shard).count {
            Dispatch::Submitted(shard, admitted(super::idris_rt_shard_reserve(shard, 1, 0, 0)))
        } else {
            Dispatch::Direct(item.cast())
        };
        item.write(Addressed { capture, value, _stop: 0, result: 0, _hole: 0, family });
        if let Dispatch::Submitted(_, epoch) = dispatch {
            let descriptor = super::Descriptor {
                token: 0, parent: 0, input: item.expose_provenance() as u64, output: 0,
                family, home, flags: super::pull::LOCAL, group: 0,
            };
            require(super::idris_rt_shard_submit(shard, epoch.get(), &descriptor) != 0);
        }
        r.write(Runner { dispatch, token: 0, pieces: item.cast(), count: 0 });
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_addressed_finish(r: *mut Runner) -> u64 {
    unsafe {
        (*r).dispatch.finish();
        (*(*r).pieces.cast::<Addressed>()).result
    }
}
