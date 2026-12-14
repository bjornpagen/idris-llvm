// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Shared prefix of a live reactor endpoint. Only the owner runs a turn.
//! While a task is suspended the pool can request cancellation. Its
//! owner alone collects the matching completion. None of these calls
//! poll or destroy foreign data under the scheduler gate.

#[path = "activity.rs"]
mod activity;
pub(crate) use activity::Activity;

unsafe extern "C" {
    pub(crate) fn idris_rt_reactor_activity() -> *mut Activity;
}

#[repr(C)]
#[derive(Default)]
pub(crate) struct Completion {
    pub task: u64,
    pub key: u64,
}

#[repr(C)]
pub(crate) struct Progress {
    pub turn: unsafe extern "C" fn(*const Self, bool) -> bool,
    pub signal: unsafe extern "C" fn(*const Self),
    pub watch: unsafe extern "C" fn(*const Self, u64, u64, bool) -> bool,
    pub cancel: unsafe extern "C" fn(u64, u64),
    pub completed: unsafe extern "C" fn(*const Self, u64, u32) -> Completion,
}
