// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Static descriptions refer to the compiler's concrete constructor layouts.
//! All dynamic data are call-local. Use an explicit traversal stack so neither
//! an input list nor a recursive data type consumes the native stack.

use super::{EXHAUSTED, INVALID, Phase, Str, context, idris_wasm_text, idris_wasm_word};
use crate::memory::buffer::Buffer;
use alloc::vec::Vec;
use core::{
    alloc::{GlobalAlloc, Layout},
    mem, ptr, slice,
};

struct Region;

#[global_allocator]
static REGION: Region = Region;

// Only temporary vectors use this allocator. They share the same lifetime
// as the decoded cells and output buffer.
unsafe impl GlobalAlloc for Region {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let align = layout.align() - 1;
        context(|c| {
            let at = c.reserve(layout.size().checked_add(align)?)?;
            Some(((at + align) & !align) as *mut u8)
        })
        .unwrap_or(ptr::null_mut())
    }

    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

// The emitter owns all three arrays. Offsets name physical slots, while
// their order in the array is source order, independent of field packing.
#[repr(C)]
struct Shape {
    kind: usize, // record, optional, sequence, tagged
    niches: usize,
    count: usize,
    ctors: *const Ctor,
}

#[repr(C)]
struct Ctor {
    size: usize,
    atom: usize,
    count: usize,
    fields: *const Field,
}

#[repr(C)]
struct Field {
    offset: usize,
    width: usize,
    kind: usize, // word, boolean, string, sum, buffer
    shape: *const Shape,
}

impl Shape {
    fn ctor(&self, tag: usize) -> Result<&Ctor, u32> {
        if tag >= self.count {
            return Err(INVALID);
        }
        Ok(unsafe { &*self.ctors.add(tag) })
    }

    fn tag(&self, value: usize) -> usize {
        if value < self.niches {
            let ctors = unsafe { slice::from_raw_parts(self.ctors, self.count) };
            ctors
                .iter()
                .position(|c| c.size == 0 && c.atom == value)
                .unwrap()
        } else {
            unsafe { *((value as *const u32).add(1)) as usize }
        }
    }
}

struct Slot<'a> {
    field: &'a Field,
    addr: *mut u8,
    // Only list tails carry a count. The first cell reads the prefix.
    remaining: Option<u32>,
}

impl Slot<'_> {
    fn read(&self) -> usize {
        let mut bytes = [0; 8];
        unsafe { ptr::copy_nonoverlapping(self.addr, bytes.as_mut_ptr(), self.field.width) };
        usize::from_le_bytes(bytes)
    }

    fn write(&self, word: usize) {
        unsafe {
            ptr::copy_nonoverlapping(word.to_le_bytes().as_ptr(), self.addr, self.field.width)
        }
    }
}

fn extend(output: &mut Vec<u8>, bytes: &[u8]) -> Result<(), u32> {
    output.try_reserve(bytes.len()).map_err(|_| EXHAUSTED)?;
    output.extend_from_slice(bytes);
    Ok(())
}

// A list is one count followed by head values. Its tail pointer and the
// two constructors are entirely private to the module.
fn list_len(shape: &Shape, mut cell: usize) -> Result<u32, u32> {
    let tail = unsafe { &*shape.ctor(1)?.fields.add(1) };
    let mut n = 0u32;
    while cell != 0 {
        cell = unsafe { *((cell + tail.offset) as *const usize) };
        n = n.checked_add(1).ok_or(EXHAUSTED)?;
    }
    Ok(n)
}

fn walk<const READ: bool>(root: &Shape, value: &mut usize, out: &mut Vec<u8>) -> Result<(), u32> {
    let field = Field {
        offset: 0,
        width: 8,
        kind: 3,
        shape: root,
    };
    let mut pending = Vec::new();
    pending.try_reserve(1).map_err(|_| EXHAUSTED)?;
    pending.push(Slot {
        field: &field,
        addr: ptr::from_mut(value).cast(),
        remaining: None,
    });
    while let Some(slot) = pending.pop() {
        if READ && let Phase::Failed(code) = context(|c| c.phase) {
            return Err(code);
        }
        let word = if READ { 0 } else { slot.read() };
        match slot.field.kind {
            0 | 1 => {
                let bytes = slot.field.width;
                if READ {
                    let bits = if slot.field.kind == 1 {
                        1
                    } else {
                        8 * bytes as u32
                    };
                    slot.write(idris_wasm_word(bits) as usize);
                } else {
                    extend(out, &word.to_le_bytes()[..bytes])?;
                }
            }
            2 | 4 => {
                if READ {
                    slot.write(if slot.field.kind == 2 {
                        idris_wasm_text() as usize
                    } else {
                        super::idris_wasm_buffer() as usize
                    });
                } else {
                    let bytes = if slot.field.kind == 2 {
                        let s = word as *const Str;
                        unsafe { slice::from_raw_parts(Str::data(s), (*s).bytes) }
                    } else {
                        unsafe { Buffer::payload(word as *const Buffer) }
                    };
                    extend(
                        out,
                        &u32::try_from(bytes.len())
                            .map_err(|_| EXHAUSTED)?
                            .to_le_bytes(),
                    )?;
                    extend(out, bytes)?;
                }
            }
            _ => {
                let shape = unsafe { &*slot.field.shape };
                let mut remaining = None;
                let tag = if shape.kind == 2 {
                    let n = if let Some(n) = slot.remaining {
                        n
                    } else if READ {
                        idris_wasm_word(32) as u32
                    } else {
                        let n = list_len(shape, word)?;
                        extend(out, &n.to_le_bytes())?;
                        n
                    };
                    remaining = n.checked_sub(1);
                    usize::from(n != 0)
                } else {
                    let bytes = match shape.kind {
                        0 => 0,
                        1 => 1,
                        _ => 4,
                    };
                    if READ {
                        idris_wasm_word(bytes * 8) as usize
                    } else {
                        let tag = shape.tag(word);
                        extend(out, &tag.to_le_bytes()[..bytes as usize])?;
                        tag
                    }
                };
                let ctor = shape.ctor(tag)?;
                let base = if READ {
                    let cell = if ctor.size == 0 {
                        ctor.atom
                    } else {
                        let cell = context(|c| c.cell(ctor.size)).ok_or(EXHAUSTED)?;
                        unsafe { (cell as *mut usize).write(1 | (tag << 32)) };
                        cell
                    };
                    slot.write(cell);
                    cell
                } else {
                    word
                };
                pending.try_reserve(ctor.count).map_err(|_| EXHAUSTED)?;
                for i in (0..ctor.count).rev() {
                    let field = unsafe { &*ctor.fields.add(i) };
                    pending.push(Slot {
                        field,
                        addr: (base + field.offset) as *mut u8,
                        remaining: if i == 1 { remaining } else { None },
                    });
                }
            }
        }
    }
    Ok(())
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_read_sum(shape: &Shape) -> usize {
    let mut value = 0;
    if let Err(code) = walk::<true>(shape, &mut value, &mut Vec::new()) {
        context(|c| c.phase = Phase::Failed(code));
    }
    value
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_write_sum(shape: &Shape, mut value: usize) -> u32 {
    let mut bytes = Vec::new();
    match walk::<false>(shape, &mut value, &mut bytes) {
        Err(code) => code,
        Ok(()) => {
            context(|c| {
                c.phase = Phase::Output {
                    at: bytes.as_ptr() as usize,
                    count: bytes.len(),
                }
            });
            mem::forget(bytes);
            0
        }
    }
}
