// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

// The endpoint belongs to the thread for its entire lifetime. The
// pull loop lends its unique generation to this thread for one
// dispatch. Outstanding join rights move back to the task on suspension.
// Zero belongs to the ordinary, unsharded owner.
#[repr(C)]
#[derive(Default)]
pub(crate) struct Activity {
    pub endpoint: *mut core::ffi::c_void,
    pub task: u64,
    pub live: usize,
}
