// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

fn main() {
    // Transitive Rust dependencies can request system libraries without using them.
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos") {
        println!("cargo::rustc-link-arg-bin=rust2idris=-Wl,-dead_strip_dylibs");
    }
}
