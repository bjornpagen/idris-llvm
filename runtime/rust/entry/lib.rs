// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Only generated programs supply the driver's stack sizes and name.
//! Keep the reference in the one archive member their main pulls in.
#![no_std]

mod layout;
use core::ffi::c_char;
use layout::{Built, Program};

unsafe extern "C" {
    static idris_rt_program_built: Built;
    #[cfg_attr(idris_rt_checked, link_name = "idris_rt_launch_checked")]
    fn idris_rt_launch(
        program: *const Program,
        argc: i32,
        argv: *const *const c_char,
        built: *const Built,
    ) -> !;
}

#[cfg_attr(idris_rt_checked, unsafe(export_name = "idris_rt_start_checked"))]
#[cfg_attr(not(idris_rt_checked), unsafe(export_name = "idris_rt_start"))]
unsafe extern "C" fn start(program: *const Program, argc: i32, argv: *const *const c_char) -> ! {
    unsafe { idris_rt_launch(program, argc, argv, &raw const idris_rt_program_built) }
}
