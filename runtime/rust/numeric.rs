// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native big-integer output over the shared `0BSD` 64-bit limb engine in `word::limbs`.

use crate::{io, memory, strings::Decimal, word::{is_small, limbs}};

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_put_big(v: i64) {
    if is_small(v) { return unsafe { Decimal::signed(v >> 1).output() }; }
    unsafe {
        limbs::decimal(v, |negative, chunks| {
            let len = limbs::decimal_width(negative, chunks);
            if len <= io::BUFFER_SIZE {
                limbs::write_decimal(io::output_room(len), negative, chunks, len);
                io::output_written(len);
            } else {
                let buf = memory::allocate(len);
                limbs::write_decimal(buf, negative, chunks, len);
                io::put_output(buf, len);
                memory::release(buf);
            }
            len
        });
    }
}
