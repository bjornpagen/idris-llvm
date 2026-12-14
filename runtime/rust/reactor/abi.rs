// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

/// The payload is first an F, then its owned Output in the same storage.
/// Only the concrete adapter knows how to poll or destroy either value.
#[repr(C)]
pub(crate) struct Methods {
    pub input: usize,
    pub size: usize,
    pub alignment_mask: usize,
    pub poll: unsafe extern "C" fn(*mut u8, u64) -> bool,
    pub destroy: unsafe extern "C" fn(*mut u8, bool, *mut u8),
}

// A cancelled poll or wait is terminal, distinct from both a pending
// poll (zero) and every negative driver status. Cancel itself joins
// synchronously and keeps its zero result when cancellation won.
pub(crate) const CANCELLED: i32 = 2;

#[repr(u8)]
#[derive(PartialEq, Clone, Copy)]
pub enum Action {
    Poll,
    Wait,
    Cancel,
    Request,
}

#[repr(u8)]
#[derive(Clone, Copy)]
pub enum Direction {
    Read,
    Write,
}
