// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

// A link owns its signal handlers, diagnostic state, LTO context and worker
// pool for the life of the process. The compiler supervises that process.
fn main() {
    let mut args: Vec<_> = std::env::args_os().collect();
    // Object mtimes in Darwin debug records change the UUID and signature.
    #[cfg(target_os = "macos")]
    args.push("-reproducible".into());
    args.push("--no-fork".into());
    link(args);
}

#[cfg(target_os = "macos")]
fn link(args: Vec<std::ffi::OsString>) {
    use mold_macho::{arch::{Arm64, Target}, driver};
    driver::main(args, [Arm64::NAME].into_iter(), |arch, parsed| {
        if arch != Arm64::NAME {
            mold_common::fatal!("unsupported target: {arch}");
        }
        driver::link::<Arm64>(parsed)
    });
}

#[cfg(target_os = "linux")]
fn link(args: Vec<std::ffi::OsString>) {
    use mold_elf::{arch::Target, driver};
    #[cfg(target_arch = "aarch64")]
    use mold_elf::arch::Arm64 as Host;
    #[cfg(target_arch = "x86_64")]
    use mold_elf::arch::X86_64 as Host;
    driver::main(args, Host::NAME, |arch, parsed| {
        if arch != Host::NAME {
            mold_common::fatal!("unsupported target: {arch}");
        }
        driver::link::<Host>(parsed)
    });
}
