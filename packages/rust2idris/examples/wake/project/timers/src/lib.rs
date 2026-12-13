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

/// An owned stream with one item per demand. The first pull can be
/// cancelled while its timer is armed.
pub struct Countdown {
    remaining: u64,
    interval: u64,
}

impl Countdown {
    pub async fn open(start: u64, interval: u64) -> Self {
        Self {
            remaining: start,
            interval,
        }
    }

    pub async fn next(&mut self) -> Option<u64> {
        let item = self.remaining;
        self.remaining = item.checked_sub(1)?;
        defer(0).await;
        Some(item)
    }

    pub async fn pause(&self) -> Result<(), i32> {
        idris_rt_reactor::sleep_ns(self.interval).await
    }
}
