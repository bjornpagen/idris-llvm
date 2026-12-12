// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Numeric text shared by the freestanding and native targets.
use super::*;
use crate::strings::{Decimal, Str};
use core::str;

struct Integer<'a> {
    neg: bool,
    base: u8,
    digits: &'a [u8],
    low: u64,
    beyond: bool,
}

enum Numeral<'a> {
    Integer(Integer<'a>),
    Decimal(&'a [u8]),
    Infinity(bool),
    Nan,
}

fn signed(text: &[u8]) -> (bool, &[u8]) {
    match text {
        [b'-', tail @ ..] => (true, tail),
        [b'+', tail @ ..] => (false, tail),
        _ => (false, text),
    }
}

fn decimal_suffix(mut tail: &[u8]) -> bool {
    let point = tail.first() == Some(&b'.');
    if point {
        let mut at = 1;
        while tail.get(at).is_some_and(u8::is_ascii_digit) {
            at += 1;
        }
        if at == 1 {
            return false;
        }
        tail = &tail[at..];
    }
    // The cast follows Idris literal syntax. Only lowercase e begins an
    // exponent, even when an external data format accepts both cases.
    if let [b'e', rest @ ..] = tail {
        let (_, digits) = signed(rest);
        return !digits.is_empty() && digits.iter().all(u8::is_ascii_digit);
    }
    point && tail.is_empty()
}

fn numeral(text: &[u8]) -> Option<Numeral<'_>> {
    let (neg, body) = signed(text);
    if !body.first()?.is_ascii_digit() {
        if body.eq_ignore_ascii_case(b"inf") || body.eq_ignore_ascii_case(b"infinity") {
            return Some(Numeral::Infinity(neg));
        }
        return body.eq_ignore_ascii_case(b"nan").then_some(Numeral::Nan);
    }
    let (base, digits) = match body {
        [b'0', b'b', tail @ ..] => (2, tail),
        [b'0', b'o', tail @ ..] => (8, tail),
        [b'0', b'x' | b'X', tail @ ..] => (16, tail),
        _ => (10, body),
    };
    let mut low = 0u64;
    let mut beyond = false;
    let mut at = 0;
    let mut grouped = false;
    loop {
        let start = at;
        while let Some(&c) = digits.get(at) {
            let mut digit = c.wrapping_sub(b'0');
            if base == 16 && digit >= 10 {
                let letter = (c | 32).wrapping_sub(b'a');
                if letter >= 6 {
                    break;
                }
                digit = letter + 10;
            }
            if digit >= base {
                break;
            }
            let (scaled, carry) = low.overflowing_mul(base as u64);
            let (sum, overflow) = scaled.overflowing_add(digit as u64);
            beyond |= carry | overflow;
            low = sum;
            at += 1;
        }
        if start == at {
            return None;
        }
        if digits.get(at) != Some(&b'_') {
            break;
        }
        grouped = true;
        at += 1;
    }
    if at == digits.len() {
        return Some(Numeral::Integer(Integer {
            neg,
            base,
            digits,
            low,
            beyond,
        }));
    }
    (base == 10 && !grouped && decimal_suffix(&digits[at..])).then_some(Numeral::Decimal(text))
}

impl Integer<'_> {
    fn big(&self) -> i64 {
        if !self.beyond {
            return single(self.neg, self.low);
        }
        limbs::from_digits(self.neg, self.base, self.digits)
    }

    fn double(&self) -> f64 {
        if !self.beyond {
            // The integer spelling -0 denotes zero. The decimal spelling
            // -0.0, handled by the binary64 reader, keeps its sign.
            let v = self.low as f64;
            return if self.neg { 0.0 - v } else { v };
        }
        let big = self.big();
        unsafe {
            let value = idris_rt_big_to_double(big);
            // A magnitude beyond u64 owns a fresh cell with no aliases.
            memory::free_cell(big as *mut u8);
            value
        }
    }
}

unsafe fn read<'a>(s: *const Str) -> Option<Numeral<'a>> {
    numeral(unsafe { slice::from_raw_parts(Str::data(s), (*s).bytes) })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_to_int(s: *const Str) -> i64 {
    let Some(Numeral::Integer(x)) = (unsafe { read(s) }) else {
        return 0;
    };
    if x.neg {
        x.low.wrapping_neg() as i64
    } else {
        x.low as i64
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_big_from_str(s: *const Str) -> i64 {
    match unsafe { read(s) } {
        Some(Numeral::Integer(x)) => x.big(),
        _ => ZERO,
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_to_double(s: *const Str) -> f64 {
    match unsafe { read(s) } {
        Some(Numeral::Integer(x)) => x.double(),
        Some(Numeral::Infinity(neg)) => {
            if neg {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            }
        }
        Some(Numeral::Nan) => f64::NAN,
        // The grammar has checked every byte. Rust's decimal conversion
        // rounds to nearest, ties to even, including overflow and underflow.
        Some(Numeral::Decimal(bytes)) => unsafe { str::from_utf8_unchecked(bytes) }
            .parse()
            .unwrap_or(0.0),
        None => 0.0,
    }
}

// Ryu supplies the shortest correctly rounded digits. Its scientific
// notation already matches Idris. Only positional outputs outside the
// Idris exponent range [-3, 9] need the point moved and an exponent.
fn double_digits(x: f64, out: &mut [u8; 24]) -> usize {
    if !x.is_finite() {
        let text: &[u8] = if x.is_nan() {
            b"nan"
        } else if x.is_sign_negative() {
            b"-inf"
        } else {
            b"inf"
        };
        out[..text.len()].copy_from_slice(text);
        return text.len();
    }
    let mut buf = ryu::Buffer::new();
    let text = buf.format_finite(x).as_bytes();
    if x == 0.0 || (1e-3..1e10).contains(&x.abs()) || text.contains(&b'e') {
        out[..text.len()].copy_from_slice(text);
        return text.len();
    }
    let sign = usize::from(x.is_sign_negative());
    let point = text.iter().position(|&c| c == b'.').unwrap();
    let first = sign
        + text[sign..]
            .iter()
            .position(|&c| c != b'0' && c != b'.')
            .unwrap();
    let power = point as i64 - first as i64 - i64::from(first < point);
    let mut at = sign;
    out[0] = b'-';
    for &c in &text[first..] {
        if c != b'.' {
            out[at] = c;
            at += 1;
            if at == sign + 1 {
                out[at] = b'.';
                at += 1;
            }
        }
    }
    while out[at - 1] == b'0' {
        at -= 1;
    }
    if out[at - 1] == b'.' {
        at -= 1;
    }
    out[at] = b'e';
    let exponent = Decimal::signed(power);
    let end = at + 1 + exponent.len;
    let dst = &mut out[at + 1..end];
    unsafe { exponent.write(dst.as_mut_ptr()) };
    end
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_text_bytes_f64(value: f64) -> usize {
    double_digits(value, &mut [0; 24])
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_str_put_f64(s: *mut Str, at: usize, value: f64) -> usize {
    let mut text = [0; 24];
    let n = double_digits(value, &mut text);
    unsafe {
        assert!(at <= (*s).bytes && n <= (*s).bytes - at);
        Str::data(s)
            .cast_mut()
            .add(at)
            .copy_from_nonoverlapping(text.as_ptr(), n);
    }
    at + n
}

#[cfg(not(target_arch = "wasm64"))]
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_f64(value: f64) {
    let mut text = [0; 24];
    let n = double_digits(value, &mut text);
    unsafe { crate::io::put_output(text.as_ptr(), n) }
}
