// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

#[cfg(not(target_feature = "simd128"))]
compile_error!("This runtime requires Memory64 and SIMD128");

use crate::{frames, memory::buffer::Buffer, strings::Str};
use core::{arch::wasm64, mem, ptr, slice, str};
mod codec;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { wasm64::unreachable() }

unsafe extern "C" {
    static __heap_base: u8;
    static idris_wasm_count: u32;
}

const INVALID: u32 = 2;
const EXHAUSTED: u32 = 3;
pub(crate) const PAGE: usize = 65536;

#[derive(Clone, Copy)]
enum Phase { Idle, Input { at: usize, remaining: usize }, Failed(u32), Running, Output { at: usize, count: usize } }

struct Call { epoch: u32, operation: u32, phase: Phase, cursor: usize }

fn context<T>(f: impl FnOnce(&mut Call) -> T) -> T {
    static mut CALL: Call = Call { epoch: 0, operation: 0, phase: Phase::Idle, cursor: 0 };
    unsafe { f(&mut *(&raw mut CALL)) }
}

impl Call {
    fn reserve(&mut self, bytes: usize) -> Option<usize> {
        if bytes > isize::MAX as usize { return None; }
        let at = self.cursor;
        let end = at.checked_add(bytes)?.checked_next_multiple_of(8)?;
        let need = end.div_ceil(PAGE).saturating_sub(wasm64::memory_size(0));
        if need != 0 && wasm64::memory_grow(0, need) == usize::MAX { return None; }
        self.cursor = end;
        Some(at)
    }

    fn take(&mut self, count: usize) -> Option<usize> {
        let Phase::Input { at, remaining } = self.phase else { return None };
        if count > remaining { self.phase = Phase::Failed(INVALID); return None; }
        self.phase = Phase::Input { at: at + count, remaining: remaining - count };
        Some(at)
    }

    fn take_blob(&mut self) -> Option<&'static [u8]> {
        let n = self.word(4) as usize;
        let src = self.take(n)?;
        Some(unsafe { slice::from_raw_parts(src as *const u8, n) })
    }

    fn word(&mut self, count: usize) -> u64 {
        let Some(src) = self.take(count) else { return 0 };
        let mut bytes = [0; 8];
        unsafe { ptr::copy_nonoverlapping(src as *const u8, bytes.as_mut_ptr(), count) };
        u64::from_le_bytes(bytes)
    }

    fn cell(&mut self, count: usize) -> Option<usize> {
        let base = self.reserve(count.checked_add(8)?)?;
        unsafe { (base as *mut usize).write(self.cursor) };
        Some(base + 8)
    }

    fn text(&mut self, bytes: usize, scalars: usize) -> Option<*mut Str> {
        let cell = self.cell(mem::size_of::<Str>().checked_add(bytes)?)? as *mut Str;
        unsafe { cell.cast::<u64>().write(1); ((*cell).bytes, (*cell).scalars) = (bytes, scalars); }
        Some(cell)
    }

    fn reply(&mut self, tag: &[u8], body: &[u8]) -> u32 {
        let count = tag.len() + body.len();
        let Some(at) = self.reserve(count) else { self.phase = Phase::Failed(EXHAUSTED); return EXHAUSTED; };
        unsafe {
            ptr::copy_nonoverlapping(tag.as_ptr(), at as *mut u8, tag.len());
            ptr::copy_nonoverlapping(body.as_ptr(), (at + tag.len()) as *mut u8, body.len());
        }
        self.phase = Phase::Output { at, count };
        0
    }
    fn fail<T>(&mut self, code: u32) -> *mut T { self.phase = Phase::Failed(code); ptr::null_mut() }
}

#[unsafe(no_mangle)]
extern "C" fn begin(id: u32, count: usize) -> u32 {
    context(|c| {
        if id >= unsafe { idris_wasm_count } || !matches!(c.phase, Phase::Idle) { return 0; }
        let Some(epoch) = c.epoch.checked_add(1) else { return 0 };
        c.cursor = (&raw const __heap_base).addr();
        let Some(at) = c.reserve(count) else { return 0 };
        (c.epoch, c.operation, c.phase) = (epoch, id, Phase::Input { at, remaining: count });
        epoch
    })
}

fn active_phase(handle: u32) -> Option<(u32, Phase)> {
    context(|c| (handle == c.epoch).then_some((c.operation, c.phase)))
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_operation(handle: u32) -> u32 {
    match active_phase(handle) { Some((op, Phase::Input { .. })) => op, _ => u32::MAX }
}
#[unsafe(no_mangle)]
extern "C" fn input(handle: u32) -> usize {
    match active_phase(handle) { Some((_, Phase::Input { at, .. })) => at, _ => 0 }
}
#[unsafe(no_mangle)]
extern "C" fn output(handle: u32) -> usize {
    match active_phase(handle) { Some((_, Phase::Output { at, .. })) => at, _ => 0 }
}
#[unsafe(no_mangle)]
extern "C" fn length(handle: u32) -> usize {
    match active_phase(handle) { Some((_, Phase::Output { count, .. })) => count, _ => 0 }
}

#[unsafe(no_mangle)]
extern "C" fn end(handle: u32) {
    let released = context(|c| {
        if handle == c.epoch && !matches!(c.phase, Phase::Idle) { c.phase = Phase::Idle; true } else { false }
    });
    if released { unsafe { frames::release() } }
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_word(width: u32) -> u64 {
    context(|c| {
        let word = c.word(width.div_ceil(8) as usize);
        if width == 1 && word > 1 { c.phase = Phase::Failed(INVALID); }
        word
    })
}

pub(crate) fn count_utf8(bytes: &[u8]) -> Option<usize> {
    let mut at = 0;
    while bytes.len() - at >= 16 {
        if wasm64::i8x16_bitmask(unsafe { wasm64::v128_load(bytes.as_ptr().add(at).cast()) }) != 0 { break; }
        at += 16;
    }
    Some(at + str::from_utf8(&bytes[at..]).ok()?.chars().count())
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_text() -> *mut Str {
    context(|c| {
        let Some(bytes) = c.take_blob() else { return ptr::null_mut() };
        let Some(scalars) = count_utf8(bytes) else { return c.fail(INVALID) };
        let Some(s) = c.text(bytes.len(), scalars) else { return c.fail(EXHAUSTED) };
        unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), Str::data(s).cast_mut(), bytes.len()) }
        s
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_buffer() -> *mut Buffer {
    context(|c| {
        let Some(bytes) = c.take_blob() else { return ptr::null_mut() };
        let Some(cell) = c.cell(mem::size_of::<Buffer>() + bytes.len()) else { return c.fail(EXHAUSTED) };
        unsafe { Buffer::init(cell as *mut Buffer, bytes.as_ptr(), bytes.len()) };
        cell as *mut Buffer
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_ready() -> u32 {
    context(|c| match c.phase {
        Phase::Failed(status) => status,
        Phase::Input { remaining: 0, .. } => { c.phase = Phase::Running; 0 }
        _ => { c.phase = Phase::Failed(INVALID); INVALID }
    })
}

fn reply_bytes(body: &[u8]) -> u32 {
    let Ok(n) = u32::try_from(body.len()) else { return EXHAUSTED };
    context(|c| c.reply(&n.to_le_bytes(), body))
}

#[unsafe(no_mangle)]
extern "C" fn idris_wasm_reply(word: u64, count: u32) -> u32 {
    context(|c| c.reply(&[], &word.to_le_bytes()[..count as usize]))
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_wasm_reply_text(s: *const Str) -> u32 { reply_bytes(unsafe { Str::as_bytes(s) }) }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_wasm_reply_buffer(b: *const Buffer) -> u32 { reply_bytes(unsafe { Buffer::payload(b) }) }

pub(crate) fn text(bytes: usize, scalars: usize) -> *mut Str {
    context(|c| c.text(bytes, scalars)).unwrap_or_else(|| wasm64::unreachable())
}
pub(crate) unsafe fn allocate(count: usize) -> *mut u8 {
    context(|c| c.cell(count)).unwrap_or_else(|| wasm64::unreachable()) as *mut u8
}
pub(crate) unsafe fn release(cell: *mut u8) {
    context(|c| {
        let base = unsafe { cell.cast::<usize>().sub(1) };
        if unsafe { base.read() } == c.cursor { c.cursor = base.addr(); }
    })
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_crash_at(_: u32, _: usize) -> ! { wasm64::unreachable() }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_crash_message_at(_: usize, _: usize) -> ! { wasm64::unreachable() }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_crash_operand_at(_: u32, _: u64, _: usize) -> ! { wasm64::unreachable() }
