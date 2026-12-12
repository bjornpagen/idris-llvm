// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{Runtime, Shard, Work, dispatch, idris_rt_shard_open, idris_rt_shard_shutdown};
use core::{
    ffi::c_void,
    mem::MaybeUninit,
    ptr::{self, NonNull},
    slice,
};

/// A single dispatcher. Neither handles nor pending jobs escape this owner.
pub struct Pool(NonNull<Runtime>);

/// A contiguous interval borrowed until this callback returns. The worker
/// owns its scratch storage and may reuse it at the next dispatch.
pub struct Chunk<'a, T> {
    pub start: usize,
    pub items: &'a mut [T],
    worker: *mut Shard,
}

impl<T> Chunk<'_, T> {
    /// Borrow aligned, uninitialized bytes from this worker's scratch slab.
    pub fn scratch(&mut self, bytes: usize, align: usize) -> Option<&mut [MaybeUninit<u8>]> {
        unsafe {
            let p = super::idris_rt_shard_scratch_alloc(self.worker, bytes, align);
            NonNull::new(p).map(|p| slice::from_raw_parts_mut(p.as_ptr().cast(), bytes))
        }
    }
}

impl Pool {
    /// The count includes the caller. Zero selects the host's default.
    pub fn new(count: u32) -> Option<Self> {
        NonNull::new(unsafe { idris_rt_shard_open(count, ptr::null()) }).map(Self)
    }

    /// Borrow captures across the entire dispatch. Each nonempty interval
    /// runs exactly once and all callbacks finish before this call returns.
    /// Panics abort at the non-unwinding callback boundary.
    pub fn for_each_chunk<T: Send, F>(&mut self, output: &mut [T], operation: F)
    where
        F: for<'a> Fn(Chunk<'a, T>) + Sync,
    {
        if output.is_empty() {
            return;
        }
        let count = output.len() as u64;
        let task = Task {
            base: output.as_mut_ptr(),
            operation: &operation,
        };
        // The pool mutex publishes the immutable task and joins every
        // pending worker before returning. The raw pointer cannot outlive it.
        let context = ptr::from_ref(&task).cast_mut().cast();
        dispatch(self.0.as_ptr(), Work::Range(invoke::<T, F>, count, context));
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        unsafe { idris_rt_shard_shutdown(self.0.as_ptr(), None, ptr::null_mut()) }
    }
}

struct Task<'a, T, F> {
    base: *mut T,
    operation: &'a F,
}

unsafe extern "C" fn invoke<T: Send, F>(
    worker: *mut Shard,
    begin: u64,
    end: u64,
    context: *mut c_void,
) where
    F: for<'a> Fn(Chunk<'a, T>) + Sync,
{
    if begin == end {
        return;
    }
    // Work::Range partitions by quotient and remainder. Only materialize our
    // slice, so another worker can simultaneously borrow its own interval.
    unsafe {
        let task = &*context.cast::<Task<'_, T, F>>();
        let start = begin as usize;
        let items = slice::from_raw_parts_mut(task.base.add(start), (end - begin) as usize);
        (*worker).scratch_used = 0;
        (task.operation)(Chunk {
            start,
            items,
            worker,
        });
        (*worker).scratch_used = 0;
    }
}
