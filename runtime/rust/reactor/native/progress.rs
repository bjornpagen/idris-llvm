// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Shared prefix of a live reactor endpoint. Only the owner runs a turn.
//! None of these calls poll or destroy foreign data under the scheduler gate.

#[path = "activity.rs"]
mod activity;
pub(crate) use activity::Activity;

unsafe extern "C" {
    pub(crate) fn idris_rt_reactor_activity() -> *mut Activity;
}

#[repr(C)]
pub(crate) struct Progress {
    pub turn: unsafe extern "C" fn(*const Self, bool) -> bool,
    pub signal: unsafe extern "C" fn(*const Self),
}
