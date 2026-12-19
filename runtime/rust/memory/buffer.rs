// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A Data.Buffer owns one cell. Its length is fixed at construction and
//! only the bytes after it are mutable. Lowering checks each range.

use super::Header;
use crate::strings::{self, Str};
use core::ptr;

#[repr(C)]
pub(crate) struct Buffer {
    header: Header,
    length: usize,
}

const _: () = {
    assert!(core::mem::offset_of!(Buffer, length) == 8);
    assert!(size_of::<Buffer>() == 16);
    assert!(align_of::<Buffer>() == 8);
};

pub(crate) unsafe fn bytes(cell: *mut u8, offset: i64) -> *mut u8 {
    unsafe { cell.add(size_of::<Buffer>() + offset as usize) }
}

pub(crate) unsafe fn length(cell: *const u8) -> usize {
    unsafe { (*cell.cast::<Buffer>()).length }
}

#[cfg(target_arch = "wasm64")]
impl Buffer {
    // The call region has already reserved the complete header and tail.
    pub(crate) unsafe fn init(cell: *mut Self, source: *const u8, length: usize) {
        unsafe {
            cell.write(Self { header: Header { count: 1, info: 0 }, length });
            ptr::copy_nonoverlapping(source, bytes(cell.cast(), 0), length);
        }
    }

    pub(crate) unsafe fn payload<'a>(cell: *const Self) -> &'a [u8] {
        unsafe { core::slice::from_raw_parts(cell.add(1).cast(), (*cell).length) }
    }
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
