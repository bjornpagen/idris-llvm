// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{
    Runtime, Shard, Work, dispatch, idris_rt_shard_open, idris_rt_shard_shutdown,
};
use core::{
    ffi::c_void,
    mem::MaybeUninit,
    ptr::{self, NonNull},
    slice,
};

/// A single dispatcher. Neither handles nor pending jobs escape this owner.
pub struct Pool(NonNull<Runtime>);

enum Partition {
    Contiguous,
    Independent,
}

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
    /// Admit an exact physical width. With zero workers, choose the host
    /// grant up to auto_limit (zero leaves that limit unrestricted).
    pub fn admit(workers: u32, auto_limit: u32) -> Result<Self, super::Admission> {
        let request = super::Request { workers, auto_limit, ..super::Request::default() };
        let (raw, _) = super::admission::start(request, super::Hooks::default(), super::Launch::Batch)?;
        Ok(Self(unsafe { NonNull::new_unchecked(raw) }))
    }

    pub fn width(&self) -> u32 {
        unsafe { self.0.as_ref().count }
    }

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
        self.schedule(output, operation, Partition::Contiguous);
    }

    /// Independent, uneven work. A free worker can claim another worker's
    /// pending job. Completion order never changes the result's index.
    pub fn for_each_job<T: Send, F>(&mut self, output: &mut [T], operation: F)
    where
        F: Fn(usize, &mut T) + Sync,
    {
        self.schedule(
            output,
            |chunk| {
                for (offset, item) in chunk.items.iter_mut().enumerate() {
                    operation(chunk.start + offset, item);
                }
            },
            Partition::Independent,
        );
    }

    fn schedule<T: Send, F>(&mut self, output: &mut [T], operation: F, partition: Partition)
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
        let rt = unsafe { self.0.as_ref() };
        let work = match partition {
            Partition::Independent if rt.count > 1 && count > u64::from(rt.count) => {
                // Exclusive pool access prevents a new batch from resetting
                // a cursor while the previous dispatch is still borrowing it.
                rt.prepare(count);
                Work::Jobs(invoke::<T, F>, count, context)
            }
            _ => Work::Range(invoke::<T, F>, count, context),
        };
        dispatch(self.0.as_ptr(), work);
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
    // Independent claims subdivide the same disjoint intervals as ranges.
    // Only materialize the interval this worker owns.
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
