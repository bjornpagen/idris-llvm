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

// Every collector reports the same terminal cancellation. Zero means
// pending for a poll or acknowledgement for a separate request. Driver
// errors are negative, including an operating system cancellation.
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
