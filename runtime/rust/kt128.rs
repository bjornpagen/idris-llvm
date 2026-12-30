// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Native RFC 9861 KangarooTwelve (KT128, 32-byte XOF prefix) over borrowed
//! byte slices, backed by `k12::CustomRefKt128`.

use crate::memory::buffer;
use core::{mem::{self, ManuallyDrop}, ptr, slice};
use k12::{CustomRefKt128, ExtendableOutput, Update, XofReader};

const DIGEST_BYTES: usize = 32;
const STATE_BYTES: usize = 512;

const OK: i64 = 0;
const ERR_ARGS: i64 = 1;
const ERR_STATE: i64 = 2;

const MAGIC_LIVE: u64 = 0x4B54_3132_384C_4956;
const MAGIC_DONE: u64 = 0x4B54_3132_3844_4F4E;
const TTC_INPUT_V1_CUSTOMIZATION: &[u8] = b"idris-llvm/ttc-input/v1";

#[repr(C)]
struct KtState {
    magic: u64,
    hasher: ManuallyDrop<CustomRefKt128<'static>>,
}

const _: () = {
    assert!(mem::size_of::<KtState>() <= STATE_BYTES);
    assert!(mem::align_of::<KtState>() <= 8);
};

fn ranges_overlap(a: *const u8, a_len: usize, b: *const u8, b_len: usize) -> bool {
    if a_len == 0 || b_len == 0 { return false; }
    let (a0, b0) = (a as usize, b as usize);
    let (Some(a1), Some(b1)) = (a0.checked_add(a_len), b0.checked_add(b_len)) else { return true };
    a0 < b1 && b0 < a1
}

unsafe fn checked_slice<'a>(ptr: *const u8, cap: usize, off: i64, len: i64) -> Option<&'a [u8]> {
    if ptr.is_null() { return None; }
    let off_u = usize::try_from(off).ok()?;
    let len_u = usize::try_from(len).ok()?;
    let end = off_u.checked_add(len_u)?;
    (end <= cap).then(|| unsafe { slice::from_raw_parts(ptr.add(off_u), len_u) })
}

unsafe fn with_state<R>(
    state: *mut u8, state_cap: usize, f: impl FnOnce(&mut KtState) -> R,
) -> Result<R, i64> {
    if state.is_null() || state_cap < STATE_BYTES { return Err(ERR_ARGS); }
    let p = state.cast::<KtState>();
    unsafe {
        if (state as usize).is_multiple_of(mem::align_of::<KtState>()) {
            let st = &mut *p;
            if st.magic != MAGIC_LIVE { return Err(ERR_STATE); }
            Ok(f(st))
        } else {
            let mut st = ptr::read_unaligned(p);
            if st.magic != MAGIC_LIVE { return Err(ERR_STATE); }
            let out = f(&mut st);
            ptr::write_unaligned(p, st);
            Ok(out)
        }
    }
}

unsafe fn init_raw(state: *mut u8, state_cap: usize, domain: i64) -> i64 {
    if state.is_null() || state_cap < STATE_BYTES { return ERR_ARGS; }
    let cust: &[u8] = match domain {
        0 => b"",
        1 => TTC_INPUT_V1_CUSTOMIZATION,
        _ => return ERR_ARGS,
    };
    let st = KtState { magic: MAGIC_LIVE, hasher: ManuallyDrop::new(CustomRefKt128::new_customized(cust)) };
    let dst = state.cast::<KtState>();
    unsafe {
        if (state as usize).is_multiple_of(mem::align_of::<KtState>()) { dst.write(st); }
        else { ptr::write_unaligned(dst, st); }
    }
    OK
}

unsafe fn update_raw(state: *mut u8, state_cap: usize, src: *const u8, src_cap: usize, off: i64, len: i64) -> i64 {
    let Some(input) = (unsafe { checked_slice(src, src_cap, off, len) }) else { return ERR_ARGS };
    if ranges_overlap(state, STATE_BYTES, input.as_ptr(), input.len()) { return ERR_ARGS; }
    match unsafe { with_state(state, state_cap, |st| st.hasher.update(input)) } {
        Ok(()) => OK,
        Err(e) => e,
    }
}

unsafe fn finalize_raw(state: *mut u8, state_cap: usize, out: *mut u8, out_cap: usize) -> i64 {
    if out.is_null() || out_cap < DIGEST_BYTES || ranges_overlap(state, STATE_BYTES, out, DIGEST_BYTES) {
        return ERR_ARGS;
    }
    let hasher = match unsafe {
        with_state(state, state_cap, |st| {
            st.magic = MAGIC_DONE;
            ManuallyDrop::take(&mut st.hasher)
        })
    } {
        Ok(h) => h,
        Err(e) => return e,
    };
    hasher.finalize_xof().read(unsafe { slice::from_raw_parts_mut(out, DIGEST_BYTES) });
    OK
}

unsafe fn oneshot_raw(
    cust: *const u8, cust_cap: usize, cust_off: i64, cust_len: i64,
    src: *const u8, src_cap: usize, src_off: i64, src_len: i64,
    out: *mut u8, out_cap: usize,
) -> i64 {
    if out.is_null() || out_cap < DIGEST_BYTES { return ERR_ARGS; }
    let Some(cust_bytes) = (unsafe { checked_slice(cust, cust_cap, cust_off, cust_len) }) else { return ERR_ARGS };
    let Some(src_bytes) = (unsafe { checked_slice(src, src_cap, src_off, src_len) }) else { return ERR_ARGS };
    if ranges_overlap(out, DIGEST_BYTES, cust_bytes.as_ptr(), cust_bytes.len())
        || ranges_overlap(out, DIGEST_BYTES, src_bytes.as_ptr(), src_bytes.len())
    {
        return ERR_ARGS;
    }
    let mut hasher = CustomRefKt128::new_customized(cust_bytes);
    hasher.update(src_bytes);
    hasher.finalize_xof().read(unsafe { slice::from_raw_parts_mut(out, DIGEST_BYTES) });
    OK
}

#[inline(never)]
#[cold]
fn fail_invariant() -> ! {
    #[cfg(not(target_arch = "wasm64"))]
    crate::idris_rt_panic();
    #[cfg(target_arch = "wasm64")]
    core::arch::wasm64::unreachable()
}

#[inline]
fn require_ok(rc: i64) {
    if rc != OK { fail_invariant(); }
}

unsafe fn buf_slice<'a>(cell: *mut u8) -> (*mut u8, usize) {
    if cell.is_null() { fail_invariant(); }
    unsafe { (buffer::bytes(cell, 0), buffer::length(cell)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_init(state: *mut u8, domain: i64) {
    let (p, cap) = unsafe { buf_slice(state) };
    require_ok(unsafe { init_raw(p, cap, domain) });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_update(state: *mut u8, src: *mut u8, off: i64, len: i64) {
    let ((sp, scap), (bp, bcap)) = unsafe { (buf_slice(state), buf_slice(src)) };
    require_ok(unsafe { update_raw(sp, scap, bp, bcap, off, len) });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_finalize(state: *mut u8, out: *mut u8) {
    let ((sp, scap), (op, ocap)) = unsafe { (buf_slice(state), buf_slice(out)) };
    require_ok(unsafe { finalize_raw(sp, scap, op, ocap) });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_oneshot(
    cust: *mut u8, cust_off: i64, cust_len: i64,
    src: *mut u8, src_off: i64, src_len: i64, out: *mut u8,
) {
    let ((cp, ccap), (sp, scap), (op, ocap)) = unsafe { (buf_slice(cust), buf_slice(src), buf_slice(out)) };
    require_ok(unsafe { oneshot_raw(cp, ccap, cust_off, cust_len, sp, scap, src_off, src_len, op, ocap) });
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_init(state: *mut u8, state_cap: usize, domain: i64) {
    require_ok(unsafe { init_raw(state, state_cap, domain) });
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_update(
    state: *mut u8, state_cap: usize, src: *const u8, src_cap: usize, off: i64, len: i64,
) {
    require_ok(unsafe { update_raw(state, state_cap, src, src_cap, off, len) });
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_finalize(state: *mut u8, state_cap: usize, out: *mut u8, out_cap: usize) {
    require_ok(unsafe { finalize_raw(state, state_cap, out, out_cap) });
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_oneshot(
    cust: *const u8, cust_cap: usize, cust_off: i64, cust_len: i64,
    src: *const u8, src_cap: usize, src_off: i64, src_len: i64, out: *mut u8, out_cap: usize,
) {
    require_ok(unsafe { oneshot_raw(cust, cust_cap, cust_off, cust_len, src, src_cap, src_off, src_len, out, out_cap) });
}
