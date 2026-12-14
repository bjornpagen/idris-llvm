// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Both hosts specialize this adapter. A ticket stays on the reactor
//! thread that admitted it, while a notification may cross threads.
#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

mod abi;
mod socket;
pub use socket::{Socket, sleep_ns};

use abi::{Action, Methods};
use core::{
    future::Future,
    marker::PhantomData,
    mem::{ManuallyDrop, MaybeUninit},
    pin::Pin,
    ptr,
    sync::atomic::AtomicU8,
    task::{Context, Poll, RawWaker, RawWakerVTable, Waker},
};

unsafe extern "C" {
    fn idris_rt_reactor_attach() -> i32;
    fn idris_rt_allocate(bytes: usize) -> *mut u8;
    fn idris_rt_release(block: *mut u8);
    fn idris_rt_reactor_start(
        op: *const u8,
        methods: *const Methods,
        source: *const u8,
        key: *mut u64,
    ) -> i32;
    fn idris_rt_reactor_step(op: *const u8, key: u64, action: Action, output: *mut u8) -> i32;
    fn idris_rt_reactor_wake(key: u64);
    fn idris_rt_panic() -> !;
}

/// A snapshot owned by the future. Neither a movable Scheme object nor
/// a borrowed native buffer address survives the call that created it.
pub struct Input {
    data: *mut u8,
    len: usize,
}

impl Input {
    #[inline]
    pub fn copy(bytes: &[u8]) -> Option<Self> {
        unsafe {
            if idris_rt_reactor_attach() != 0 {
                return None;
            }
            let data = idris_rt_allocate(bytes.len().max(1));
            ptr::copy_nonoverlapping(bytes.as_ptr(), data, bytes.len());
            Some(Self { data, len: bytes.len() })
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        unsafe { core::slice::from_raw_parts(self.data, self.len) }
    }
}

impl Drop for Input {
    #[inline]
    fn drop(&mut self) {
        unsafe { idris_rt_release(self.data) }
    }
}

// A clone carries only a never-reused key. Even a wake after the owning
// shard has shut down cannot reference its former storage.
fn parent(key: *const ()) -> RawWaker {
    RawWaker::new(
        key,
        &RawWakerVTable::new(parent, wake, wake, |_| {}),
    )
}
fn wake(key: *const ()) {
    unsafe { idris_rt_reactor_wake(key.addr() as u64) }
}

unsafe extern "C" fn poll<F: Future>(data: *mut u8, key: u64) -> bool {
    let waker = unsafe { Waker::from_raw(parent(ptr::without_provenance(key as usize))) };
    let future = unsafe { Pin::new_unchecked(&mut *data.cast::<F>()) };
    match future.poll(&mut Context::from_waker(&waker)) {
        Poll::Pending => false,
        Poll::Ready(value) => unsafe {
            data.cast::<F>().drop_in_place();
            data.cast::<F::Output>().write(value);
            true
        },
    }
}

unsafe extern "C" fn destroy<F: Future>(data: *mut u8, ready: bool, output: *mut u8) {
    unsafe {
        if !ready {
            data.cast::<F>().drop_in_place();
        } else if output.is_null() {
            data.cast::<F::Output>().drop_in_place();
        } else {
            output
                .cast::<F::Output>()
                .write(data.cast::<F::Output>().read());
        }
    }
}

union Payload<F: Future> {
    _running: ManuallyDrop<F>,
    _done: ManuallyDrop<F::Output>,
}

/// Give each sealed operation its own static, with a distinct address even
/// for operations returning the same type. The result type is invariant.
pub struct Operation<T> {
    identity: AtomicU8,
    result: PhantomData<fn(T) -> T>,
}

impl<T: 'static> Operation<T> {
    pub const fn new() -> Self {
        Self {
            identity: AtomicU8::new(0),
            result: PhantomData,
        }
    }

    /// # Safety
    /// Called by the program thread after runtime startup. The admitted
    /// adapter must poll without blocking or reentering the owner. It may
    /// retain only owned inputs. Its destructor must end all external
    /// resource access before returning, without reentry or unwinding.
    #[inline]
    pub unsafe fn start<F: Future<Output = T> + 'static>(
        &'static self,
        future: F,
    ) -> Result<Ticket<T>, i32> {
        let error = unsafe { idris_rt_reactor_attach() };
        if error != 0 {
            return Err(error);
        }
        let methods = const {
            &Methods {
                input: size_of::<F>(),
                size: size_of::<Payload<F>>(),
                alignment_mask: align_of::<Payload<F>>() - 1,
                poll: poll::<F>,
                destroy: destroy::<F>,
            }
        };
        let mut source = ManuallyDrop::new(future);
        let mut key = 0;
        let error = unsafe {
            idris_rt_reactor_start(
                self.identity.as_ptr(),
                methods,
                ptr::from_ref(&*source).cast(),
                &mut key,
            )
        };
        if error != 0 {
            unsafe { ManuallyDrop::drop(&mut source) };
            Err(error)
        } else {
            Ok(self.ticket(key))
        }
    }

    /// Recover an operation-specific ticket on the program thread. The gate
    /// checks both the static operation and the still-live key on use.
    #[inline]
    pub fn ticket(&'static self, key: u64) -> Ticket<T> {
        Ticket {
            op: self,
            key,
            local: PhantomData,
        }
    }

    /// May run on another thread. The owner grants the receipt after cleanup.
    #[inline]
    pub fn request_cancel(&'static self, key: u64) -> Result<(), i32> {
        let status = unsafe {
            idris_rt_reactor_step(
                self.identity.as_ptr(),
                key,
                Action::Request,
                ptr::null_mut(),
            )
        };
        if status < 0 { Err(-status) } else { Ok(()) }
    }
}

#[must_use]
pub struct Ticket<T: 'static> {
    op: &'static Operation<T>,
    key: u64,
    local: PhantomData<*mut ()>,
}

impl<T> Ticket<T> {
    #[inline]
    pub fn into_raw(self) -> u64 {
        ManuallyDrop::new(self).key
    }

    #[inline]
    fn step(&mut self, action: Action) -> Result<Poll<Option<T>>, i32> {
        let mut output = MaybeUninit::<T>::uninit();
        let status = unsafe {
            idris_rt_reactor_step(
                self.op.identity.as_ptr(),
                self.key,
                action,
                output.as_mut_ptr().cast(),
            )
        };
        if status == 0 && action == Action::Poll {
            return Ok(Poll::Pending);
        }
        self.key = 0;
        match status {
            1 => Ok(Poll::Ready(Some(unsafe { output.assume_init() }))),
            abi::CANCELLED => Ok(Poll::Ready(None)),
            0 if action == Action::Cancel => Ok(Poll::Ready(None)),
            error if error < 0 => Err(-error),
            _ => unsafe { idris_rt_panic() },
        }
    }

    #[inline]
    pub fn poll(&mut self) -> Result<Poll<Option<T>>, i32> {
        self.step(Action::Poll)
    }

    #[inline]
    fn join(mut self, action: Action) -> Result<Option<T>, i32> {
        match self.step(action)? {
            Poll::Ready(winner) => Ok(winner),
            Poll::Pending => unsafe { idris_rt_panic() },
        }
    }

    /// None is a committed cancellation, never a driver error.
    #[inline]
    pub fn wait(self) -> Result<Option<T>, i32> {
        self.join(Action::Wait)
    }

    /// A committed result wins over a later cancellation.
    #[inline]
    pub fn cancel(self) -> Result<Option<T>, i32> {
        self.join(Action::Cancel)
    }
}

impl<T> Drop for Ticket<T> {
    #[inline]
    fn drop(&mut self) {
        if self.key != 0 {
            unsafe {
                idris_rt_reactor_step(
                    self.op.identity.as_ptr(),
                    self.key,
                    Action::Cancel,
                    ptr::null_mut(),
                )
            };
        }
    }
}
