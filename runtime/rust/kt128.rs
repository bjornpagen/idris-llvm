// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Native RFC 9861 KangarooTwelve (KT128, 32-byte XOF prefix) over borrowed
//! byte slices, backed by `k12::CustomRefKt128`.
//!
//! One core serves the native static archive, the freestanding Wasm64 library
//! archive, and the Chez bootstrap support image. Streaming state lives inside
//! a caller-owned `Buffer` of fixed size with zero heap allocations, zero
//! self-referential pointers, and zero custom finalizers, so an abandoned or
//! failing computation reclaims its storage automatically on both hosts.

use crate::memory::buffer;
use core::{mem, ptr, slice};
use k12::{CustomRefKt128, ExtendableOutput, Update, XofReader};

const DIGEST_BYTES: usize = 32;
const STATE_BYTES: usize = 512;

const OK: i64 = 0;
const ERR_ARGS: i64 = 1;
const ERR_STATE: i64 = 2;

const MAGIC_LIVE: u64 = 0x4B54_3132_384C_4956;
const MAGIC_DONE: u64 = 0x4B54_3132_3844_4F4E;

const DOMAIN_RAW: i64 = 0;
const DOMAIN_TTC_INPUT_V1: i64 = 1;
const TTC_INPUT_V1_CUSTOMIZATION: &[u8] = b"idris-llvm/ttc-input/v1";

#[repr(C)]
struct KtState {
    magic: u64,
    hasher: CustomRefKt128<'static>,
}

const _: () = {
    assert!(mem::size_of::<KtState>() <= STATE_BYTES);
    assert!(mem::align_of::<KtState>() <= 8);
};

fn domain_bytes(domain: i64) -> Option<&'static [u8]> {
    match domain {
        DOMAIN_RAW => Some(b""),
        DOMAIN_TTC_INPUT_V1 => Some(TTC_INPUT_V1_CUSTOMIZATION),
        _ => None,
    }
}

fn ranges_overlap(a: *const u8, a_len: usize, b: *const u8, b_len: usize) -> bool {
    if a_len == 0 || b_len == 0 {
        return false;
    }
    let a0 = a as usize;
    let b0 = b as usize;
    let Some(a1) = a0.checked_add(a_len) else {
        return true;
    };
    let Some(b1) = b0.checked_add(b_len) else {
        return true;
    };
    a0 < b1 && b0 < a1
}

unsafe fn checked_slice<'a>(ptr: *const u8, cap: usize, off: i64, len: i64) -> Option<&'a [u8]> {
    if ptr.is_null() || off < 0 || len < 0 {
        return None;
    }
    let off_u = usize::try_from(off).ok()?;
    let len_u = usize::try_from(len).ok()?;
    let end = off_u.checked_add(len_u)?;
    if end > cap {
        return None;
    }
    // SAFETY: `off_u + len_u <= cap` and `ptr` addresses `cap` valid bytes.
    // An empty range at `off_u == cap` produces a valid zero-length slice.
    Some(unsafe { slice::from_raw_parts(ptr.add(off_u), len_u) })
}

unsafe fn init_raw(state: *mut u8, state_cap: usize, domain: i64) -> i64 {
    if state.is_null() || state_cap < STATE_BYTES {
        return ERR_ARGS;
    }
    let Some(cust) = domain_bytes(domain) else {
        return ERR_ARGS;
    };
    let st = KtState {
        magic: MAGIC_LIVE,
        hasher: CustomRefKt128::new_customized(cust),
    };
    let dst = state.cast::<KtState>();
    // SAFETY: `state` has at least `STATE_BYTES >= size_of::<KtState>()` writable bytes.
    unsafe {
        if (state as usize).is_multiple_of(mem::align_of::<KtState>()) {
            dst.write(st);
        } else {
            ptr::write_unaligned(dst, st);
        }
    }
    OK
}

unsafe fn update_raw(
    state: *mut u8,
    state_cap: usize,
    src: *const u8,
    src_cap: usize,
    off: i64,
    len: i64,
) -> i64 {
    if state.is_null() || state_cap < STATE_BYTES {
        return ERR_ARGS;
    }
    let Some(input) = (unsafe { checked_slice(src, src_cap, off, len) }) else {
        return ERR_ARGS;
    };
    if ranges_overlap(state, STATE_BYTES, input.as_ptr(), input.len()) {
        return ERR_ARGS;
    }
    let p = state.cast::<KtState>();
    // SAFETY: `state` is non-overlapping with `input` and has at least `STATE_BYTES` bytes.
    unsafe {
        if (state as usize).is_multiple_of(mem::align_of::<KtState>()) {
            let st = &mut *p;
            if st.magic != MAGIC_LIVE {
                return ERR_STATE;
            }
            st.hasher.update(input);
        } else {
            let mut st = ptr::read_unaligned(p);
            if st.magic != MAGIC_LIVE {
                return ERR_STATE;
            }
            st.hasher.update(input);
            ptr::write_unaligned(p, st);
        }
    }
    OK
}

unsafe fn finalize_raw(
    state: *mut u8,
    state_cap: usize,
    out: *mut u8,
    out_cap: usize,
) -> i64 {
    if state.is_null() || state_cap < STATE_BYTES || out.is_null() || out_cap < DIGEST_BYTES {
        return ERR_ARGS;
    }
    if ranges_overlap(state, STATE_BYTES, out, DIGEST_BYTES) {
        return ERR_ARGS;
    }
    let p = state.cast::<KtState>();
    // SAFETY: `state` and `out` are valid, disjoint writable regions of sufficient length.
    let hasher = unsafe {
        if (state as usize).is_multiple_of(mem::align_of::<KtState>()) {
            let st = &mut *p;
            if st.magic != MAGIC_LIVE {
                return ERR_STATE;
            }
            st.magic = MAGIC_DONE;
            ptr::read(&st.hasher)
        } else {
            let st = ptr::read_unaligned(p);
            if st.magic != MAGIC_LIVE {
                return ERR_STATE;
            }
            ptr::write_unaligned(state.cast::<u64>(), MAGIC_DONE);
            st.hasher
        }
    };
    let digest = unsafe { slice::from_raw_parts_mut(out, DIGEST_BYTES) };
    hasher.finalize_xof().read(digest);
    OK
}

unsafe fn oneshot_raw(
    cust: *const u8,
    cust_cap: usize,
    cust_off: i64,
    cust_len: i64,
    src: *const u8,
    src_cap: usize,
    src_off: i64,
    src_len: i64,
    out: *mut u8,
    out_cap: usize,
) -> i64 {
    if out.is_null() || out_cap < DIGEST_BYTES {
        return ERR_ARGS;
    }
    let Some(cust_bytes) = (unsafe { checked_slice(cust, cust_cap, cust_off, cust_len) }) else {
        return ERR_ARGS;
    };
    let Some(src_bytes) = (unsafe { checked_slice(src, src_cap, src_off, src_len) }) else {
        return ERR_ARGS;
    };
    if ranges_overlap(out, DIGEST_BYTES, cust_bytes.as_ptr(), cust_bytes.len())
        || ranges_overlap(out, DIGEST_BYTES, src_bytes.as_ptr(), src_bytes.len())
    {
        return ERR_ARGS;
    }
    let mut hasher = CustomRefKt128::new_customized(cust_bytes);
    hasher.update(src_bytes);
    let digest = unsafe { slice::from_raw_parts_mut(out, DIGEST_BYTES) };
    hasher.finalize_xof().read(digest);
    OK
}

#[inline(never)]
#[cold]
fn fail_invariant() -> ! {
    #[cfg(not(target_arch = "wasm64"))]
    {
        crate::idris_rt_panic()
    }
    #[cfg(target_arch = "wasm64")]
    {
        core::arch::wasm64::unreachable()
    }
}

#[inline]
fn require_ok(rc: i64) {
    if rc != OK {
        fail_invariant();
    }
}

// Native and freestanding Wasm64 entry points operate directly on `Data.Buffer` cells.

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_init(state: *mut u8, domain: i64) {
    if state.is_null() {
        fail_invariant();
    }
    require_ok(unsafe { init_raw(buffer::bytes(state, 0), buffer::length(state), domain) });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_update(
    state: *mut u8,
    src: *mut u8,
    off: i64,
    len: i64,
) {
    if state.is_null() || src.is_null() {
        fail_invariant();
    }
    require_ok(unsafe {
        update_raw(
            buffer::bytes(state, 0),
            buffer::length(state),
            buffer::bytes(src, 0),
            buffer::length(src),
            off,
            len,
        )
    });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_finalize(state: *mut u8, out: *mut u8) {
    if state.is_null() || out.is_null() {
        fail_invariant();
    }
    require_ok(unsafe {
        finalize_raw(
            buffer::bytes(state, 0),
            buffer::length(state),
            buffer::bytes(out, 0),
            buffer::length(out),
        )
    });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_kt128_oneshot(
    cust: *mut u8,
    cust_off: i64,
    cust_len: i64,
    src: *mut u8,
    src_off: i64,
    src_len: i64,
    out: *mut u8,
) {
    if cust.is_null() || src.is_null() || out.is_null() {
        fail_invariant();
    }
    require_ok(unsafe {
        oneshot_raw(
            buffer::bytes(cust, 0),
            buffer::length(cust),
            cust_off,
            cust_len,
            buffer::bytes(src, 0),
            buffer::length(src),
            src_off,
            src_len,
            buffer::bytes(out, 0),
            buffer::length(out),
        )
    });
}

// Chez bootstrap entry points borrow Chez bytevectors synchronously without copying.

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_init(
    state: *mut u8,
    state_cap: usize,
    domain: i64,
) {
    require_ok(unsafe { init_raw(state, state_cap, domain) });
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_update(
    state: *mut u8,
    state_cap: usize,
    src: *const u8,
    src_cap: usize,
    off: i64,
    len: i64,
) {
    require_ok(unsafe { update_raw(state, state_cap, src, src_cap, off, len) });
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_finalize(
    state: *mut u8,
    state_cap: usize,
    out: *mut u8,
    out_cap: usize,
) {
    require_ok(unsafe { finalize_raw(state, state_cap, out, out_cap) });
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_kt128_oneshot(
    cust: *const u8,
    cust_cap: usize,
    cust_off: i64,
    cust_len: i64,
    src: *const u8,
    src_cap: usize,
    src_off: i64,
    src_len: i64,
    out: *mut u8,
    out_cap: usize,
) {
    require_ok(unsafe {
        oneshot_raw(
            cust, cust_cap, cust_off, cust_len, src, src_cap, src_off, src_len, out, out_cap,
        )
    });
}
