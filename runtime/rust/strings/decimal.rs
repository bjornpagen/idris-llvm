// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::Str;

pub(crate) struct Decimal {
    negative: bool,
    value: u64,
    pub(crate) len: usize,
}

impl Decimal {
    pub(crate) fn unsigned(value: u64) -> Self {
        let len = value.checked_ilog10().unwrap_or(0) as usize + 1;
        Self {
            value,
            len,
            negative: false,
        }
    }

    pub(crate) fn signed(value: i64) -> Self {
        let mut d = Self::unsigned(value.unsigned_abs());
        d.negative = value < 0;
        d.len += d.negative as usize;
        d
    }

    pub(crate) unsafe fn write(self, dst: *mut u8) {
        let mut v = self.value;
        unsafe {
            let mut p = dst.add(self.len);
            loop {
                p = p.sub(1);
                p.write(b'0' + (v % 10) as u8);
                v /= 10;
                if v == 0 {
                    break;
                }
            }
            if self.negative {
                dst.write(b'-');
            }
        }
    }

    pub(crate) unsafe fn at(self, s: *mut Str, offset: usize) -> usize {
        let n = self.len;
        unsafe {
            assert!(offset <= (*s).bytes && n <= (*s).bytes - offset);
            self.write(Str::data(s).cast_mut().add(offset));
        }
        offset + n
    }

    #[cfg(not(target_arch = "wasm64"))]
    pub(crate) unsafe fn output(self) {
        let n = self.len;
        unsafe {
            self.write(crate::io::output_room(n));
            crate::io::output_written(n);
        }
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_text_bytes_s(x: i64) -> usize {
    Decimal::signed(x).len
}
#[unsafe(no_mangle)]
extern "C" fn idris_rt_text_bytes_u(x: u64) -> usize {
    Decimal::unsigned(x).len
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_s(s: *mut Str, at: usize, x: i64) -> usize {
    unsafe { Decimal::signed(x).at(s, at) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_u(s: *mut Str, at: usize, x: u64) -> usize {
    unsafe { Decimal::unsigned(x).at(s, at) }
}
#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_s(value: i64) {
    unsafe { Decimal::signed(value).output() }
}
#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_u(value: u64) {
    unsafe { Decimal::unsigned(value).output() }
}
