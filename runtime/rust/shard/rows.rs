// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A prepared, independent row kernel can run serially or in disjoint ranges.
//! Learn from requested calls only. Never replay writes for calibration.

use super::{Runtime, Shard, Work, dispatch, monotonic};
use core::{ffi::c_void, ptr};

type Entry = unsafe extern "C" fn(*mut *mut c_void, i64, i64);

#[derive(Clone, Copy)]
enum Mode {
    Serial,
    Pool,
}

// First use touches mappings. Then alternate the order within each pair.
// Retain only the measurements needed to compare the two medians.
#[derive(Clone, Copy)]
enum Phase {
    Warm,
    SerialA,
    PoolA(u64),
    PoolB(u64, u64),
    SerialB(u64, u64, u64),
    SerialC(u64, u64, u64, u64),
    PoolC(u64, u64, u64),
    Chosen(Mode),
}

fn median(a: u64, b: u64, c: u64) -> u64 {
    a.min(b).max(a.max(b).min(c))
}

impl Phase {
    fn run<F: FnOnce(Mode)>(self, execute: F) -> Option<Self> {
        use Mode::{Pool, Serial};
        use Phase::*;
        // The caller supplies one invocation. A clock failure must neither
        // skip that invocation nor retry it after it has written the output.
        let timed = |mode, run: F| {
            let start = monotonic::nanos();
            run(mode);
            Some(monotonic::nanos()?.wrapping_sub(start?))
        };
        Some(match self {
            Warm => {
                execute(Serial);
                SerialA
            }
            SerialA => PoolA(timed(Serial, execute)?),
            PoolA(a) => PoolB(a, timed(Pool, execute)?),
            PoolB(a, x) => SerialB(a, x, timed(Pool, execute)?),
            SerialB(a, x, y) => SerialC(a, timed(Serial, execute)?, x, y),
            SerialC(a, b, x, y) => PoolC(median(a, b, timed(Serial, execute)?), x, y),
            PoolC(serial, x, y) => Chosen(if median(x, y, timed(Pool, execute)?) < serial {
                Pool
            } else {
                Serial
            }),
            Chosen(mode) => {
                execute(mode);
                self
            }
        })
    }
}

pub struct RowPlan {
    entry: Entry,
    rows: i64,
    span: i64,
    phase: Phase,
}

const _: () = assert!(size_of::<RowPlan>() <= 64 && align_of::<RowPlan>() <= align_of::<u64>());

struct Call {
    entry: Entry,
    span: i64,
    args: *mut *mut c_void,
}

impl Call {
    fn run(&self, mut begin: i64, end: i64) {
        while begin < end {
            let next = begin + (end - begin).min(self.span);
            unsafe { (self.entry)(self.args, begin, next) };
            begin = next;
        }
    }
}

unsafe extern "C" fn run_range(_: *mut Shard, begin: u64, end: u64, ctx: *mut c_void) {
    unsafe { &*ctx.cast::<Call>() }.run(begin as i64, end as i64);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_prepare_rows(
    plan: *mut RowPlan,
    rows: i64,
    span: i64,
    entry: Option<Entry>,
) -> bool {
    let Some(entry) = entry else { return false };
    if plan.is_null() || rows < 0 || span <= 0 {
        return false;
    }
    unsafe {
        plan.write(RowPlan {
            entry,
            rows,
            span,
            phase: Phase::Warm,
        })
    };
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_run_rows(
    raw: *mut Runtime,
    plan: *mut RowPlan,
    args: *mut *mut c_void,
) -> bool {
    let (Some(rt), Some(plan)) = (unsafe { raw.as_ref() }, unsafe { plan.as_mut() }) else {
        return false;
    };
    if plan.rows == 0 {
        return true;
    }
    if args.is_null() {
        return false;
    }
    let call = Call {
        entry: plan.entry,
        span: plan.span,
        args,
    };
    if rt.count == 1 || plan.rows == 1 {
        call.run(0, plan.rows);
        return true;
    }
    let execute = |mode| match mode {
        Mode::Serial => call.run(0, plan.rows),
        Mode::Pool => {
            let ctx = ptr::from_ref(&call).cast_mut().cast();
            dispatch(raw, Work::Range(run_range, plan.rows as u64, ctx));
        }
    };
    plan.phase = plan
        .phase
        .run(execute)
        .unwrap_or(Phase::Chosen(Mode::Serial));
    true
}
