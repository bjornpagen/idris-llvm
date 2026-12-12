// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Freestanding primitives linked into the native runtime archive.
//! Heap storage and termination belong to the runtime that calls us.

#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

mod frames;
mod strings;
