// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use reactor::{Operation, Socket, sleep_ns};
use std::{
    future::poll_fn,
    io::Write,
    os::{fd::IntoRawFd, unix::net::UnixStream},
    sync::{Arc, Barrier, atomic::{AtomicUsize, Ordering}, mpsc::channel},
    task::Poll,
    thread,
};

unsafe extern "C" {
    fn idris_rt_allocate(bytes: usize) -> *mut u8;
    fn idris_rt_release(ptr: *mut u8);
    fn idris_rt_reactor_attach() -> i32;
    fn idris_rt_shard_detach();
}

static JOB: Operation<usize> = Operation::new();
static OTHER: Operation<usize> = Operation::new();

struct DropRecord(Arc<AtomicUsize>);
impl Drop for DropRecord {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

fn run(shard: usize, barrier: &Barrier) {
    let mut polls = 0;
    let (send, receive) = channel();
    let mut target = unsafe { JOB.start(poll_fn(move |cx| {
        polls += 1;
        if polls == 1 {
            send.send(cx.waker().clone()).unwrap();
            Poll::Pending
        } else {
            Poll::Ready(shard)
        }
    })) }.unwrap();
    let count = Arc::new(AtomicUsize::new(0));
    let seen = count.clone();
    let mut idle = unsafe { JOB.start(poll_fn(move |_| {
        seen.fetch_add(1, Ordering::SeqCst);
        Poll::Pending
    })) }.unwrap();
    assert!(target.poll().unwrap().is_pending());
    assert!(idle.poll().unwrap().is_pending());
    let key = target.into_raw();
    let waker = receive.recv().unwrap();
    let copy = waker.clone();
    barrier.wait();
    let remote = thread::spawn(move || {
        assert!(JOB.ticket(key).poll().is_err());
        assert!(OTHER.request_cancel(key).is_err());
        copy.wake_by_ref();
        copy.wake();
    });
    assert_eq!(JOB.ticket(key).wait().unwrap(), Some(shard));
    remote.join().unwrap();
    assert_eq!(count.load(Ordering::SeqCst), 1);
    assert_eq!(idle.cancel().unwrap(), None);
    assert!(JOB.request_cancel(key).is_err());

    let drops = Arc::new(AtomicUsize::new(0));
    let dropped = DropRecord(drops.clone());
    let (tx,rx) = channel();
    let pending = unsafe { JOB.start(poll_fn(move |_| {
        let _ = &dropped;
        tx.send(()).unwrap();
        Poll::Pending
    })) }.unwrap().into_raw();
    let cancel = thread::spawn(move || {
        rx.recv().unwrap();
        JOB.request_cancel(pending).unwrap();
    });
    assert_eq!(JOB.ticket(pending).wait(), Ok(None));
    cancel.join().unwrap();
    assert_eq!(drops.load(Ordering::SeqCst), 1);

    let mut children = Vec::new();
    for i in 0..129 {
        let timer = unsafe { JOB.start(async move {
            sleep_ns(((i*53)%131 + 1) as u64 * 100_000).await.unwrap();
            i
        }) }.unwrap();
        children.push((i, timer));
    }
    let (read, mut write) = UnixStream::pair().unwrap();
    let mut socket = unsafe { Socket::from_fd(read.into_raw_fd()) }.unwrap();
    let mut transfer = unsafe { JOB.start(async move {
        let mut msg = [0];
        assert_eq!(socket.recv(&mut msg).await.unwrap(), 1);
        msg[0] as usize
    }) }.unwrap();
    assert!(transfer.poll().unwrap().is_pending());
    write.write_all(&[123]).unwrap();
    assert_eq!(transfer.wait().unwrap(), Some(123));
    for (i, timer) in children.into_iter().rev() {
        if i % 3 == 0 {
            drop(timer);
        } else {
            assert_eq!(timer.wait().unwrap(), Some(i));
        }
    }
    let stranded = DropRecord(drops.clone());
    let key = unsafe { JOB.start(async move {
        let _hold = stranded;
        0
    }) }.unwrap().into_raw();
    unsafe { idris_rt_shard_detach() };
    assert!(JOB.request_cancel(key).is_err());
    assert_eq!(drops.load(Ordering::SeqCst), 2);
    waker.wake();
}

fn main() {
    for _ in 0..4 {
        let barrier = Barrier::new(8);
        thread::scope(|scope| {
            let mut workers = Vec::new();
            for id in 0..8 {
                let barrier = &barrier;
                workers.push(scope.spawn(move || {
                    assert_eq!(unsafe { idris_rt_reactor_attach() }, 0);
                    let mut blocks = Vec::new();
                    for size in 1..=2048 {
                        unsafe {
                            let ptr = idris_rt_allocate(size);
                            ptr.write_bytes(93, size);
                            blocks.push((ptr.expose_provenance(), size));
                        }
                    }
                    run(id, barrier);
                    blocks
                }));
            }
            assert_eq!(unsafe { idris_rt_reactor_attach() }, 0);
            for worker in workers {
                for (address, size) in worker.join().unwrap() {
                    unsafe {
                        let ptr = std::ptr::with_exposed_provenance_mut::<u8>(address);
                        assert_eq!(*ptr.add(size-1), 93);
                        idris_rt_release(ptr);
                    }
                }
            }
            unsafe { idris_rt_shard_detach() };
        });
    }
    println!("reactors, wakes, timers, socket readiness, cancellation and remote frees passed");
}
