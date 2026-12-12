// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Records shared by the program entry and the runtime's stack runner.

#[repr(C)]
pub(super) struct Plan {
    pub stack: usize,
    pub frame: usize,
    pub signal: usize,
}

#[repr(C)]
pub(super) struct Built {
    pub plan: Plan,
    pub name: *const u8,
    pub name_len: usize,
}

#[repr(C)]
pub(super) struct Program {
    pub body: extern "C" fn(),
    pub required: u64,
    #[cfg(idris_rt_checked)]
    pub release_cells: extern "C" fn(),
}
