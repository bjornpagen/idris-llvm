// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Shared prefix of a live reactor endpoint. Only the owner runs a turn.
//! While it is parked, the scheduler may signal this endpoint under the
//! pool gate. A CPU-only image needs neither a driver nor its archive member.

#[repr(C)]
pub(crate) struct Progress {
    pub turn: unsafe extern "C" fn(*const Self, bool) -> bool,
    pub signal: unsafe extern "C" fn(*const Self),
}
