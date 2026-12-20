// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! An explicit batch fixes the piece extent. The owner reserves output
//! links before publication and retains the input until all claims drain.

use super::{
    Hooks, Launch, Request, Shard, Start, admission, idris_rt_shard_attach,
    idris_rt_shard_primary, idris_rt_shard_publish, idris_rt_shard_pull,
    idris_rt_shard_ready, idris_rt_shard_shutdown,
    idris_rt_shard_submit_all, pull, require,
};
use core::{
    ffi::c_void,
    mem::MaybeUninit,
    num::NonZeroU64,
    ptr::{self, NonNull, null_mut},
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
    unsafe { &*raw.cast::<super::Runtime>() }.lease.as_ref().map_or(0, |lease| lease.place(INHERITED))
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
struct Pieces {
    base: *mut Piece,
    len: usize,
    capacity: usize,
}

impl Pieces {
    fn new() -> Self {
        Self { base: null_mut(), len: 0, capacity: 0 }
    }

    fn push(&mut self, item: Piece) {
        if self.len == self.capacity {
            let limit = isize::MAX as usize / size_of::<Piece>();
            if self.len == limit {
                unsafe { idris_rt_out_of_memory() }
            }
            self.capacity = (self.capacity * 2).clamp(1, limit);
            unsafe {
                let larger = idris_rt_allocate(self.capacity * size_of::<Piece>()).cast::<Piece>();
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

impl Drop for Pieces {
    fn drop(&mut self) {
        if !self.base.is_null() {
            unsafe { idris_rt_release(self.base.cast()) }
        }
    }
}

// Only the caller of a nonempty submission has an epoch to release.
enum Dispatch {
    Worker(*mut Shard),
    Submitted(*mut Shard, NonZeroU64),
    Drained,
}

impl Dispatch {
    unsafe fn drain(&mut self) {
        if let Self::Submitted(shard, epoch) = self {
            require(unsafe { pull::idris_rt_shard_release(*shard, epoch.get()) });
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
    List { pieces: Pieces, root: *mut u8 },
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

// A nonempty submission must have drained before the owner takes its result.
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

// The root owns the only slot. Its value borrows the primary's storage
// until close, so neither worker creation nor a fresh grant is a job argument.
#[derive(Clone, Copy)]
pub struct Domain {
    owner: NonNull<Shard>,
    greatest_home: u32,
}

#[cold]
fn refuse(reason: &'static str, error: i32) -> ! {
    unsafe { idris_rt_domain_refused(reason.as_ptr(), reason.len(), error) }
}

// Zero would delegate sizing to pthreads. The executable must instead
// supply the stack bound derived for its dispatcher and workers.
unsafe extern "C" fn worker_stack() -> u64 {
    match unsafe { idris_rt_domain_stack() } {
        0 => refuse("missing ordered worker stack bound", 0),
        bytes => bytes,
    }
}

// The executable supplies both sides of the checked contract before user
// code starts. The primary participates even when there are no addressed jobs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_open(
    slot: *mut *mut Domain, entry: Option<Start>, grant: u32, width: u32, greatest_home: u32,
) {
    unsafe {
        // A second open must not replace a live domain or its affinity lease.
        let Some(slot) = slot.as_mut() else { refuse("missing ordered domain slot", 0) };
        if !slot.is_null() { refuse("ordered domain already open", 0) }
        let Some(entry) = entry else { refuse("missing ordered worker entry", 0) };
        // Zero has an automatic meaning in the lower-level tool API.
        if width == 0 { refuse("zero ordered width", 0) }
        if grant == 0 { refuse("missing ordered domain grant", 0) }
        if width != grant { refuse("ordered width differs from grant", 0) }
        if greatest_home >= width { refuse("ordered home outside requested width", 0) }

        let request = Request { workers: width, minimum: width, auto_limit: 0, placement: 0 };
        let hooks = Hooks {
            start_thread: None, stack_bytes: Some(worker_stack),
            scratch_bytes: super::DEFAULT_SCRATCH, create_thread: None,
        };
        let (rt, _) = admission::start(request, hooks, Launch::Native(entry)).unwrap_or_else(|a| {
            // Keep the process OOM contract distinct from resource refusal.
            if a.refusal == 6 || a.error == libc::ENOMEM { idris_rt_out_of_memory() }
            refuse(a.reason(), a.error)
        });
        let owner = NonNull::new(idris_rt_shard_primary(rt)).unwrap_or_else(|| libc::abort());
        require(owner.as_ref().count == width);
        #[cfg(target_os = "linux")]
        idris_rt_domain_affinity(rt.cast(), Some(place::<true>), Some(place::<false>));
        let domain = &raw mut (*exchange(owner.as_ptr())).domain;
        domain.write(Domain { owner, greatest_home });
        *slot = domain;
    }
}

unsafe fn domain(slot: *const *mut Domain) -> Domain {
    // Calls before open and after close have no admission to borrow.
    let Some(d) = (unsafe { slot.as_ref().and_then(|p| p.as_ref()) }) else {
        refuse("ordered domain is not open", 0)
    };
    unsafe { require(idris_rt_shard_primary(d.owner.as_ref().rt) == d.owner.as_ptr()) };
    *d
}

unsafe fn primary(slot: *const *mut Domain, width: u32, home: u32) -> *mut Shard {
    let d = unsafe { domain(slot) };
    // A call can carry a dynamic home. Check its actual value before
    // reserving output or exposing a descriptor to another thread.
    if width != unsafe { d.owner.as_ref().count } { refuse("ordered call width differs from grant", 0) }
    if home > d.greatest_home { refuse("ordered home outside admitted range", 0) }
    d.owner.as_ptr()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_close(slot: *mut *mut Domain) {
    unsafe {
        let rt = domain(slot).owner.as_ref().rt;
        slot.write(null_mut());
        #[cfg(target_os = "linux")]
        idris_rt_domain_affinity(null_mut(), None, None);
        idris_rt_shard_shutdown(rt, None, null_mut());
    }
}

// The owner reserves the complete result, including each scan's return
// record. The interval borrows these pointers to initialize the payload.
// A scalar returns in a register and requires no record.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_map(
    slot: *const *mut Domain,
    width: u32,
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
    additional: u32,
) -> *mut Runner {
    unsafe {
        let shard = primary(slot, width, 0);
        let slot_fits = |offset: usize| {
            offset >= 8 && offset.is_multiple_of(8) && offset <= size.saturating_sub(8)
        };
        require(size <= i64::MAX as usize && slot_fits(link));
        require(record == 0 || (record <= i64::MAX as usize && item != link && slot_fits(item)));
        let mut root = end;
        let mut next = &raw mut root;
        let mut pieces = Pieces::new();
        while xs != nil {
            let first = xs;
            let start = next;
            for _ in 0..=additional {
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
        let r = runner(Dispatch::Drained, Destination::List { pieces, root });
        // Empty inputs have no leaf to claim. Every other batch goes
        // through the admitted domain, including a single piece.
        if count != 0 {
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
        drop(pieces);
        idris_rt_release(r.cast());
        root
    }
}

// An addressed service borrows a single input and result word.
#[repr(C)]
struct Register {
    capture: *const u8,
    first: u64,
    stop: u64,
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
    && core::mem::offset_of!(Register, capture) == 0
    && core::mem::offset_of!(Register, family) == core::mem::offset_of!(Piece, family)
    && core::mem::offset_of!(Register, first) == 8
    && core::mem::offset_of!(Register, stop) == 16
    && core::mem::offset_of!(Register, result) == 24
    && size_of::<Register>() == size_of::<Piece>()
);

pub(super) struct Exchange {
    domain: Domain,
    runner: Runner,
    item: Register,
}

unsafe fn exchange(shard: *mut Shard) -> *mut Exchange {
    unsafe { (*(*shard).rt).slot((*shard).id).service.get().cast() }
}

// Logical owner computations never enter this API. A physical request
// lends its register only to the exact non-transferable home.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_ordered_address(
    slot: *const *mut Domain,
    width: u32,
    family: u32,
    capture: *const u8,
    home: u32,
    value: u64,
) -> *mut Runner {
    unsafe {
        let shard = primary(slot, width, home);
        let exchange = exchange(shard);
        let r = &raw mut (*exchange).runner;
        let item = &raw mut (*exchange).item;
        let epoch = admitted(super::idris_rt_shard_reserve(shard, 1, 0, 0));
        let dispatch = Dispatch::Submitted(shard, epoch);
        item.write(Register { capture, first: value, stop: 0, result: 0, family });
        r.write(Runner { dispatch, token: 0, destination: Destination::Register(item) });
        let descriptor = super::Descriptor {
            token: 0, parent: 0, input: item.expose_provenance() as u64, output: 0,
            family, home, flags: super::pull::LOCAL, group: 0,
        };
        require(super::idris_rt_shard_submit(shard, epoch.get(), &descriptor) != 0);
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
