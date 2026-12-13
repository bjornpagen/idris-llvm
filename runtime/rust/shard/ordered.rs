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

pub struct Runner {
    shard: *mut Shard,
    token: u64,
    epoch: u64,
    pieces: *mut Piece,
    count: usize,
    direct: *mut Piece,
}

unsafe fn runner(shard: *mut Shard) -> *mut Runner {
    unsafe {
        let r = idris_rt_allocate(size_of::<Runner>()).cast::<Runner>();
        r.write(Runner { shard, token: 0, epoch: 0, pieces: null_mut(), count: 0, direct: null_mut() });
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
        runner(shard)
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
        let r = runner(null_mut());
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
            (*r).direct = (*r).pieces;
            return r;
        }
        let shard = primary(slot, entry);
        (*r).shard = shard;
        let epoch = idris_rt_shard_submit_all(
            shard, count as u64, family, (*r).pieces.expose_provenance() as u64, size_of::<Piece>() as u64,
        );
        if epoch == 0 {
            idris_rt_out_of_memory();
        }
        (*r).epoch = epoch;
        r
    }
}

// Returning to the pull loop publishes the just-filled piece. Waiting
// primary and worker shards use the same dispatcher and leaf code.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_next(r: *mut Runner) -> *mut Piece {
    unsafe {
        let Some(r) = r.as_mut() else { return null_mut() };
        if r.shard.is_null() {
            return core::mem::replace(&mut r.direct, null_mut());
        }
        if r.token != 0 {
            require(idris_rt_shard_publish(r.shard, r.token, 0, 0));
            r.token = 0;
        }
        let mut job = MaybeUninit::uninit();
        if !idris_rt_shard_pull(r.shard, job.as_mut_ptr(), true) {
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
        if (*r).epoch != 0 {
            require(idris_rt_shard_release((*r).shard, (*r).epoch));
        }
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

// The exclusive scope owns this exchange until the primary has joined.
// Store one in the domain, eliminating per-invocation allocations.
pub(super) struct Exchange {
    runner: Runner,
    item: Addressed,
}

// The source supplies a logical home. Check it against the actual grant
// before creating an obligation. No thief can claim a LOCAL request.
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
        if home >= (*shard).count {
            let why = b"service home outside admitted shard domain";
            idris_rt_domain_refused(why.as_ptr(), why.len(), 0);
        }
        let epoch = super::idris_rt_shard_reserve(shard, 1, 0, 0);
        if epoch == 0 {
            idris_rt_out_of_memory();
        }
        let exchange = (*(*slot)).service.get().cast::<Exchange>();
        let r = &raw mut (*exchange).runner;
        let item = &raw mut (*exchange).item;
        item.write(Addressed { capture, value, _stop: 0, result: 0, _hole: 0, family });
        r.write(Runner { shard, token: 0, epoch, pieces: item.cast(), count: 0, direct: null_mut() });
        let descriptor = super::Descriptor {
            token: 0, parent: 0, input: item.expose_provenance() as u64, output: 0,
            family, home, flags: super::pull::LOCAL, group: 0,
        };
        require(super::idris_rt_shard_submit(shard, epoch, &descriptor) != 0);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_addressed_finish(r: *mut Runner) -> u64 {
    unsafe {
        require(idris_rt_shard_release((*r).shard, (*r).epoch));
        (*(*r).pieces.cast::<Addressed>()).result
    }
}
