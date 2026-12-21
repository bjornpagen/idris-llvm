// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A prepared kernel borrows disjoint row ranges for one batch at a time.

use super::{Launch, Runtime, Work, dispatch};
use core::ffi::c_void;

type Entry = unsafe extern "C" fn(*mut *mut c_void, i64, i64);

pub struct RowPlan {
    entry: Entry,
    rows: i64,
    span: i64,
}

const _: () = assert!(size_of::<RowPlan>() <= 64 && align_of::<RowPlan>() <= align_of::<u64>());

pub(super) struct Call {
    entry: Entry,
    span: i64,
    args: *mut *mut c_void,
}

impl Call {
    pub(super) fn run(&self, mut begin: i64, end: i64) {
        while begin < end {
            let next = begin + (end - begin).min(self.span);
            unsafe { (self.entry)(self.args, begin, next) };
            begin = next;
        }
    }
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
    unsafe { plan.write(RowPlan { entry, rows, span }) };
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_run_rows(
    raw: *mut Runtime,
    plan: *const RowPlan,
    args: *mut *mut c_void,
) -> bool {
    let (Some(rt), Some(plan)) = (unsafe { raw.as_ref() }, unsafe { plan.as_ref() }) else {
        return false;
    };
    if !matches!(rt.launch, Launch::Batch) { return false; }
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
    dispatch(raw, Work::Rows(plan.rows as u64, &call))
}
