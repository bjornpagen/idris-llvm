// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{Relaxed, Runtime, require};
use core::ops::Range;

// The remainder is assigned to the first lanes. Every endpoint is bounded
// by total, even when total * id would overflow.
pub(super) fn interval(total: u64, id: u32, count: u32) -> Range<u64> {
    require(id < count);
    let (i, width) = (u64::from(id), u64::from(count));
    let (len, rest) = (total / width, total % width);
    let start = i * len + i.min(rest);
    start..start + len + u64::from(i < rest)
}

#[derive(Clone)]
pub(super) struct Locality {
    pub(super) cache: Range<u32>,
    pub(super) node: Range<u32>,
    pub(super) package: Range<u32>,
}

impl Locality {
    pub(super) fn floating(count: u32) -> Self {
        Self { cache: 0..count, node: 0..count, package: 0..count }
    }

    // Each ring excludes every closer lane. Rotate the cut in the outer
    // interval, visiting each remaining contiguous piece at most once.
    pub(super) fn peers(&self, id: u32, count: u32, mut visit: impl FnMut(Range<u32>) -> bool) {
        let mut inner = id..id + 1;
        for ring in [&self.cache, &self.node, &self.package, &(0..count)] {
            if *ring == inner {
                continue;
            }
            let n = (inner.start - ring.start) + (ring.end - inner.end);
            require(n > 0);
            let offset = (id - ring.start) % n;
            let left = inner.start - ring.start;
            let spans = if offset < left {
                let cut = ring.start + offset;
                [cut..inner.start, inner.end..ring.end, ring.start..cut]
            } else {
                let cut = inner.end + (offset - left);
                [cut..ring.end, ring.start..inner.start, inner.end..cut]
            };
            for span in spans {
                if !span.is_empty() && visit(span) {
                    return;
                }
            }
            inner = ring.clone();
        }
    }
}

impl Runtime {
    fn available(&self, id: u32) -> &core::sync::atomic::AtomicU64 {
        unsafe { &(*self.words.add((id / 64) as usize)).0 }
    }

    // Quotient/remainder partitioning puts every empty lane at the end.
    // Only this prefix belongs to the current generation.
    fn active_lanes(&self, total: u64) -> u32 {
        total.min(self.count.into()) as u32
    }

    // Only the exclusive dispatcher writes ones. A claimant clears a bit
    // exactly once, on taking the last interval in that lane. The bitmap
    // can be stale-positive. Completion is determined by the join.
    pub(super) fn prepare(&self, total: u64) -> u32 {
        let active = self.active_lanes(total);
        for i in 0..active {
            self.slot(i).cursor.0.store(0, Relaxed);
        }
        for i in (0..active).step_by(64) {
            let bits = active.saturating_sub(i).min(64);
            self.available(i).store(u64::MAX.checked_shr(64 - bits).unwrap_or(0), Relaxed);
        }
        active
    }

    // Successful claims are disjoint. Exhaustion is permanent until the
    // joining dispatcher has retired all loans and resets the cursors.
    fn take(&self, total: u64, victim: u32) -> Option<Range<u64>> {
        let width = self.count;
        let lane = interval(total, victim, width);
        let len = lane.end - lane.start;
        let cursor = &self.slot(victim).cursor.0;
        let mut end = 0;
        // Small claims at either edge leave both a heavy prefix and
        // a heavy tail stealable. For n < len, n < end <= len.
        let start = cursor.try_update(Relaxed, Relaxed, |n| {
            (n < len).then(|| {
                end = n + 1 + n.min(len - n - 1) / u64::from(width);
                end
            })
        }).ok()?;
        if end == len {
            self.available(victim).fetch_and(!(1u64 << (victim % 64)), Relaxed);
        }
        Some(lane.start + start..lane.start + end)
    }

    pub(super) fn claim(&self, total: u64, id: u32, lane: &mut u32) -> Option<Range<u64>> {
        let active = self.active_lanes(total);
        // A late or spurious wake can still steal from an active victim.
        // Its own old cursor and the inactive bitmap words remain untouched.
        if *lane < active && let Some(range) = self.take(total, *lane) {
            return Some(range);
        }
        let mut found = None;
        self.slot(id).locality.peers(id, self.count, |span| {
            let mut first = span.start;
            let end = span.end.min(active);
            while first < end {
                let base = first & !63;
                let mut bits = self.available(first).load(Relaxed) & (u64::MAX << (first - base));
                first = base.saturating_add(64).min(end);
                while bits != 0 {
                    let victim = base + bits.trailing_zeros();
                    if victim >= first {
                        break;
                    }
                    bits &= bits - 1;
                    if let Some(range) = self.take(total, victim) {
                        *lane = victim;
                        found = Some(range);
                        return true;
                    }
                }
            }
            false
        });
        found
    }

    pub(super) fn jobs(&self, total: u64, id: u32, mut run: impl FnMut(Range<u64>)) {
        let mut lane = id;
        while let Some(range) = self.claim(total, id, &mut lane) {
            run(range);
        }
    }
}
