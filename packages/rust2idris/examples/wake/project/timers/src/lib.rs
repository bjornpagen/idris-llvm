// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![no_std]

use core::future::{Future, poll_fn};
use core::task::Poll;

/// Yield the owner once. The wake deliberately arrives during the poll.
pub fn defer(value: i32) -> impl Future<Output = i32> {
    let mut pending = true;
    poll_fn(move |cx| {
        if core::mem::take(&mut pending) {
            cx.waker().wake_by_ref();
            Poll::Pending
        } else {
            Poll::Ready(value)
        }
    })
}

/// The driver owns both the deadline and removal of interest on drop.
pub async fn delay(nanos: u64, value: u32) -> Result<u32, i32> {
    idris_rt_reactor::sleep_ns(nanos).await?;
    Ok(value)
}
