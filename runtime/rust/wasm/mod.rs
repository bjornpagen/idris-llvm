// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! One private, synchronous call per freestanding instance. The host copies
//! the answer before end releases the entire region, including any cells
//! that outlived the operation. A trap invalidates the whole instance.

#[cfg(not(target_feature = "simd128"))]
compile_error!("This runtime requires Memory64 and SIMD128");

use crate::{frames, strings::Str};
use core::{arch::wasm64, mem, ptr, slice, str};
mod codec;
pub(crate) mod integer;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    wasm64::unreachable()
}

unsafe extern "C" {
    static __heap_base: u8;
    static idris_wasm_count: u32;
}

const INVALID: u32 = 2;
const EXHAUSTED: u32 = 3;
pub(crate) const PAGE: usize = 65536;

#[derive(Clone, Copy)]
enum Phase {
    Idle,
    Input { at: usize, remaining: usize },
    Failed(u32),
    Running,
    Output { at: usize, count: usize },
}

struct Call {
    epoch: u32,
    operation: u32,
    phase: Phase,
    cursor: usize,
}

// No imports, threads or callbacks can re-enter an export. Keep the
// exclusive borrow inside a single operation on the context.
fn context<T>(f: impl FnOnce(&mut Call) -> T) -> T {
    static mut CALL: Call = Call {
        epoch: 0,
        operation: 0,
        phase: Phase::Idle,
        cursor: 0,
    };
    unsafe { f(&mut *(&raw mut CALL)) }
}

impl Call {
    fn reserve(&mut self, bytes: usize) -> Option<usize> {
        // Bound every backing allocation by Rust's maximum slice length.
        if bytes > isize::MAX as usize {
            return None;
        }
        let at = self.cursor.checked_add(7)? & !7;
        let end = at.checked_add(bytes)?;
        let pages = end.div_ceil(PAGE);
        let need = pages.saturating_sub(wasm64::memory_size(0));
        if need != 0 && wasm64::memory_grow(0, need) == usize::MAX {
            return None;
        }
        self.cursor = end;
        Some(at)
    }

    fn take(&mut self, count: usize) -> Option<usize> {
        let Phase::Input { at, remaining } = self.phase else {
            return None;
        };
        if count > remaining {
            self.phase = Phase::Failed(INVALID);
            return None;
        }
        self.phase = Phase::Input {
            at: at + count,
            remaining: remaining - count,
        };
        Some(at)
    }

    fn word(&mut self, count: usize) -> u64 {
        let Some(src) = self.take(count) else {
            return 0;
        };
        let mut bytes = [0; 8];
        unsafe { ptr::copy_nonoverlapping(src as *const u8, bytes.as_mut_ptr(), count) };
        u64::from_le_bytes(bytes)
    }

    // The private allocation prefix holds the end for unsized drops.
    // Idris sees only the aligned, unchanged cell header that follows.
    fn cell(&mut self, count: usize) -> Option<usize> {
        let base = self.reserve(count.checked_add(8)?)?;
        unsafe { (base as *mut usize).write(self.cursor) };
        Some(base + 8)
    }

    fn text(&mut self, bytes: usize, scalars: usize) -> Option<*mut Str> {
        let cell = self.cell(mem::size_of::<Str>().checked_add(bytes)?)? as *mut Str;
        unsafe {
            cell.cast::<u64>().write(1);
            (*cell).bytes = bytes;
            (*cell).scalars = scalars;
        }
        Some(cell)
    }

    fn reply(&mut self, tag: &[u8], body: &[u8]) -> u32 {
        let count = tag.len() + body.len();
        let Some(at) = self.reserve(count) else {
            self.phase = Phase::Failed(EXHAUSTED);
            return EXHAUSTED;
        };
        unsafe {
            ptr::copy_nonoverlapping(tag.as_ptr(), at as *mut u8, tag.len());
            ptr::copy_nonoverlapping(body.as_ptr(), (at + tag.len()) as *mut u8, body.len());
        }
        self.phase = Phase::Output { at, count };
        0
    }
}

#[unsafe(no_mangle)]
extern "C" fn begin(id: u32, count: usize) -> u32 {
    context(|c| {
        if id >= unsafe { idris_wasm_count } || !matches!(c.phase, Phase::Idle) {
            return 0;
        }
        // Never recycle a handle. Exhaustion requires a fresh instance.
        let Some(epoch) = c.epoch.checked_add(1) else {
            return 0;
        };
        c.cursor = (&raw const __heap_base).addr();
        let Some(at) = c.reserve(count) else { return 0 };
        c.epoch = epoch;
        c.operation = id;
        c.phase = Phase::Input {
            at,
            remaining: count,
        };
        epoch
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_operation(handle: u32) -> u32 {
    context(|c| match c.phase {
        Phase::Input { .. } if handle == c.epoch => c.operation,
        _ => u32::MAX,
    })
}

#[unsafe(no_mangle)]
extern "C" fn input(handle: u32) -> usize {
    context(|c| match c.phase {
        Phase::Input { at, .. } if handle == c.epoch => at,
        _ => 0,
    })
}

#[unsafe(no_mangle)]
extern "C" fn output(handle: u32) -> usize {
    context(|c| match c.phase {
        Phase::Output { at, .. } if handle == c.epoch => at,
        _ => 0,
    })
}

#[unsafe(no_mangle)]
extern "C" fn length(handle: u32) -> usize {
    context(|c| match c.phase {
        Phase::Output { count, .. } if handle == c.epoch => count,
        _ => 0,
    })
}

#[unsafe(no_mangle)]
extern "C" fn end(handle: u32) {
    let released = context(|c| {
        if handle == c.epoch && !matches!(c.phase, Phase::Idle) {
            c.phase = Phase::Idle;
            return true;
        }
        false
    });
    if released {
        unsafe { frames::release() }
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_word(width: u32) -> u64 {
    context(|c| {
        let count = width.div_ceil(8) as usize;
        let word = c.word(count);
        if width == 1 && word > 1 {
            c.phase = Phase::Failed(INVALID);
        }
        word
    })
}

// ASCII blocks have one scalar per byte. Once a block contains a high
// bit, validate the entire suffix so no scalar can straddle the split.
pub(crate) fn count_utf8(bytes: &[u8]) -> Option<usize> {
    let mut at = 0;
    while bytes.len() - at >= 16 {
        let block = unsafe { wasm64::v128_load(bytes.as_ptr().add(at).cast()) };
        if wasm64::i8x16_bitmask(block) != 0 {
            break;
        }
        at += 16;
    }
    Some(at + str::from_utf8(&bytes[at..]).ok()?.chars().count())
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_text() -> *mut Str {
    context(|c| {
        let n = c.word(4) as usize;
        let Some(src) = c.take(n) else {
            return ptr::null_mut();
        };
        let bytes = unsafe { slice::from_raw_parts(src as *const u8, n) };
        let Some(scalars) = count_utf8(bytes) else {
            c.phase = Phase::Failed(INVALID);
            return ptr::null_mut();
        };
        let Some(s) = c.text(n, scalars) else {
            c.phase = Phase::Failed(EXHAUSTED);
            return ptr::null_mut();
        };
        unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), Str::data(s).cast_mut(), n) }
        s
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_ready() -> u32 {
    context(|c| match c.phase {
        Phase::Failed(status) => status,
        Phase::Input { remaining: 0, .. } => {
            c.phase = Phase::Running;
            0
        }
        _ => {
            c.phase = Phase::Failed(INVALID);
            INVALID
        }
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_reply(word: u64, count: u32) -> u32 {
    context(|c| c.reply(&[], &word.to_le_bytes()[..count as usize]))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_wasm_reply_text(s: *const Str) -> u32 {
    reply_bytes(unsafe { slice::from_raw_parts(Str::data(s), (*s).bytes) })
}

fn reply_bytes(body: &[u8]) -> u32 {
    let Ok(n) = u32::try_from(body.len()) else {
        return EXHAUSTED;
    };
    context(|c| c.reply(&n.to_le_bytes(), body))
}

// Only the byte count and payload cross the wire. The compiler checks
// the private constructor layout before emitting a call to this codec.
#[repr(C)]
struct Buffer {
    header: u64,
    raw: *mut u64,
    size: usize,
}

impl Buffer {
    unsafe fn bytes<'a>(b: *const Self) -> &'a [u8] {
        unsafe { slice::from_raw_parts((*b).raw.add(1).cast(), (*b).size) }
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_buffer() -> *mut Buffer {
    context(|c| {
        let n = c.word(4) as usize;
        let Some(src) = c.take(n) else {
            return ptr::null_mut();
        };
        let (Some(raw), Some(cell)) = (c.cell(8 + n), c.cell(mem::size_of::<Buffer>())) else {
            c.phase = Phase::Failed(EXHAUSTED);
            return ptr::null_mut();
        };
        let raw = raw as *mut u64;
        let b = cell as *mut Buffer;
        unsafe {
            raw.write(1);
            ptr::copy_nonoverlapping(src as *const u8, raw.add(1).cast(), n);
            b.write(Buffer {
                header: 1,
                raw,
                size: n,
            });
        }
        b
    })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_wasm_reply_buffer(b: *const Buffer) -> u32 {
    reply_bytes(unsafe { Buffer::bytes(b) })
}

pub(crate) fn text(bytes: usize, scalars: usize) -> *mut Str {
    context(|c| c.text(bytes, scalars)).unwrap_or_else(|| wasm64::unreachable())
}

pub(crate) unsafe fn grow(old: *mut Str, need: usize) -> *mut Str {
    let cap = if old.is_null() {
        0
    } else {
        unsafe { (*old).bytes }
    };
    let new = text(need.max(cap * 2), 0);
    if !old.is_null() {
        unsafe {
            ptr::copy_nonoverlapping(Str::data(old), Str::data(new).cast_mut(), cap);
            release(old.cast())
        }
    }
    new
}

// A linked dead cell lives until the end of the region. Its allocation
// prefix can therefore hold the next address, always below the cursor.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_dying_push(cell: *mut usize, top: usize) -> *mut usize {
    unsafe { cell.sub(1).write(top) };
    cell
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_dying_next(cell: *const usize) -> usize {
    unsafe { cell.sub(1).read() }
}

pub(crate) unsafe fn allocate(count: usize) -> *mut u8 {
    context(|c| c.cell(count)).unwrap_or_else(|| wasm64::unreachable()) as *mut u8
}

// Reclaim a dropped top cell immediately. Other dead storage belongs
// to the enclosing call region and is released together at end.
pub(crate) unsafe fn release(cell: *mut u8) {
    context(|c| {
        let base = unsafe { cell.cast::<usize>().sub(1) };
        if unsafe { base.read() } == c.cursor {
            c.cursor = base.addr();
        }
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_crash_at(_: u32, _: usize, _: usize) -> ! {
    wasm64::unreachable()
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_crash_message_at(_: usize, _: usize, _: usize) -> ! {
    wasm64::unreachable()
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_crash_operand_at(_: u32, _: u64, _: usize, _: usize) -> ! {
    wasm64::unreachable()
}
