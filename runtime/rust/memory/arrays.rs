// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A ranked descriptor continues after the offset with rank sizes and
//! rank strides, both in elements. Only reference-free elements reach here.

use core::{num::NonZeroUsize, ptr};

#[repr(C)]
struct MemRef {
    allocated: *mut u8,
    aligned: *mut u8,
    offset: isize,
}

const _: () = {
    assert!(size_of::<MemRef>() == 24);
    assert!(core::mem::offset_of!(MemRef, aligned) == 8);
    assert!(core::mem::offset_of!(MemRef, offset) == 16);
};

struct View {
    first: *mut u8,
    steps: *const isize,
}

impl View {
    unsafe fn new(raw: *const MemRef, rank: usize, bytes: isize) -> Self {
        unsafe {
            Self {
                first: (*raw).aligned.wrapping_offset((*raw).offset * bytes),
                steps: raw.add(1).cast::<isize>().add(rank),
            }
        }
    }
}

// Coordinates are the mixed-radix digits of the row number. No traversal
// stack is needed, and a self-copy is valid even for negative strides.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_memref_copy(
    rank: i64,
    stride: i32,
    from: *const MemRef,
    to: *const MemRef,
) {
    let rank = rank as usize;
    let bytes = stride as u32 as isize;
    unsafe {
        let sizes = from.add(1).cast::<isize>();
        let src = View::new(from, rank, bytes);
        let dst = View::new(to, rank, bytes);
        if rank == 0 {
            ptr::copy(src.first, dst.first, bytes as usize);
            return;
        }
        let last = rank - 1;
        let width = *sizes.add(last);
        if width <= 0 {
            return;
        }
        let src_step = *src.steps.add(last) * bytes;
        let dst_step = *dst.steps.add(last) * bytes;
        let mut rows = 1usize;
        for dim in 0..last {
            rows *= *sizes.add(dim) as usize;
        }
        for row in 0..rows {
            let (mut a, mut b, mut n) = (0isize, 0isize, row);
            for dim in (0..last).rev() {
                // A zero dimension makes the row count zero.
                let size = NonZeroUsize::new_unchecked(*sizes.add(dim) as usize);
                let index = (n % size) as isize;
                n /= size;
                a += index * *src.steps.add(dim);
                b += index * *dst.steps.add(dim);
            }
            let source = src.first.offset(a * bytes);
            let target = dst.first.offset(b * bytes);
            if src_step == bytes && dst_step == bytes {
                ptr::copy(source, target, (width * bytes) as usize);
            } else {
                for col in 0..width {
                    ptr::copy(
                        source.offset(col * src_step),
                        target.offset(col * dst_step),
                        bytes as usize,
                    );
                }
            }
        }
    }
}
