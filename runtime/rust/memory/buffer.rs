// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! The lowering checks each Data.Buffer range. Payload bytes follow the
//! count and tag, with no alignment requirement for an individual slice.

use super::Header;
use crate::strings::{self, Str};
use core::ptr;

pub(crate) unsafe fn bytes(cell: *mut u8, offset: i64) -> *mut u8 {
    unsafe { cell.add(size_of::<Header>() + offset as usize) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_buffer_copy(
    src: *mut u8,
    from: i64,
    len: i64,
    dst: *mut u8,
    to: i64,
) {
    unsafe {
        ptr::copy(bytes(src, from), bytes(dst, to), len as usize);
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_buffer_set_string(cell: *mut u8, offset: i64, s: *const Str) {
    unsafe {
        ptr::copy_nonoverlapping(Str::data(s), bytes(cell, offset), (*s).bytes);
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_buffer_get_string(
    cell: *mut u8,
    offset: i64,
    len: i64,
) -> *const Str {
    unsafe { strings::decode_utf8(bytes(cell, offset), len as usize) }
}
