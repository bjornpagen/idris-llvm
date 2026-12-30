// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A Data.Buffer owns one cell. Its length is fixed at construction and
//! only the bytes after it are mutable. Range operations verify bounds.

use super::Header;
use crate::strings::{self, Str};
use core::ptr;

#[repr(C)]
pub(crate) struct Buffer { header: Header, length: usize }

const _: () = {
    assert!(core::mem::offset_of!(Buffer, length) == 8 && size_of::<Buffer>() == 16 && align_of::<Buffer>() == 8);
};

pub(crate) unsafe fn bytes(cell: *mut u8, offset: i64) -> *mut u8 {
    unsafe { cell.add(size_of::<Buffer>() + offset as usize) }
}

pub(crate) unsafe fn length(cell: *const u8) -> usize {
    unsafe { (*cell.cast::<Buffer>()).length }
}

pub(crate) unsafe fn checked_range(cell: *mut u8, offset: i64, len: i64) -> (*mut u8, usize) {
    let cap = unsafe { length(cell) };
    if offset < 0 || len < 0 || (offset as usize) > cap || (len as usize) > cap - (offset as usize) {
        #[cfg(not(target_arch = "wasm64"))]
        crate::end::crash_cause(5);
        #[cfg(target_arch = "wasm64")]
        core::arch::wasm64::unreachable();
    }
    (unsafe { bytes(cell, offset) }, len as usize)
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
unsafe extern "C" fn idris_rt_io_buffer_copy(src: *mut u8, from: i64, len: i64, dst: *mut u8, to: i64) {
    let ((s, n), (d, _)) = unsafe { (checked_range(src, from, len), checked_range(dst, to, len)) };
    unsafe { ptr::copy(s, d, n); }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_buffer_set_string(cell: *mut u8, offset: i64, s: *const Str) {
    let (dst, n) = unsafe { checked_range(cell, offset, (*s).bytes as i64) };
    unsafe { ptr::copy_nonoverlapping(Str::data(s), dst, n); }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_buffer_get_string(cell: *mut u8, offset: i64, len: i64) -> *const Str {
    let (src, n) = unsafe { checked_range(cell, offset, len) };
    unsafe { strings::decode_utf8(src, n) }
}
