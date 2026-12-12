// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use core::{
    ffi::c_void,
    mem::{self, MaybeUninit},
    ptr,
    sync::atomic::{AtomicPtr, Ordering},
};

pub(crate) fn thread_stack_minimum() -> usize {
    unsafe { libc::sysconf(libc::_SC_THREAD_STACK_MIN).max(0) as usize }
}

pub(crate) fn signal_stack_minimum() -> usize {
    // Linux's AT_MINSIGSTKSZ reflects the register state the kernel saves.
    #[cfg(target_os = "linux")]
    {
        let min = unsafe { libc::getauxval(51) as usize };
        if min != 0 {
            return min;
        }
    }
    libc::MINSIGSTKSZ
}

pub(crate) unsafe fn run_thread(
    run: extern "C" fn(*mut c_void) -> *mut c_void,
    arg: *mut c_void,
    stack: *mut u8,
    size: usize,
) -> bool {
    // The Darwin libc crate exposes setstackaddr but omits setstack.
    unsafe extern "C" {
        fn pthread_attr_setstack(
            attr: *mut libc::pthread_attr_t,
            base: *mut c_void,
            n: usize,
        ) -> i32;
    }
    unsafe {
        let mut attr = MaybeUninit::uninit();
        if libc::pthread_attr_init(attr.as_mut_ptr()) != 0 {
            return false;
        }
        let mut id = MaybeUninit::uninit();
        let started = pthread_attr_setstack(attr.as_mut_ptr(), stack.cast(), size) == 0
            && libc::pthread_create(id.as_mut_ptr(), attr.as_ptr(), run, arg) == 0;
        libc::pthread_attr_destroy(attr.as_mut_ptr());
        if !started {
            return false;
        }

        // The worker inherited our old mask. Leave process signals to that
        // thread while this one is only waiting for the join.
        let mut all = mem::zeroed();
        let mut before = mem::zeroed();
        libc::sigfillset(&mut all);
        libc::pthread_sigmask(libc::SIG_BLOCK, &all, &mut before);
        libc::pthread_join(id.assume_init(), ptr::null_mut());
        libc::pthread_sigmask(libc::SIG_SETMASK, &before, ptr::null_mut());
        true
    }
}

pub(crate) unsafe fn use_signal_stack(p: *mut u8, n: usize) {
    unsafe {
        let mut alt: libc::stack_t = mem::zeroed();
        alt.ss_sp = p.cast();
        alt.ss_size = n;
        libc::sigaltstack(&alt, ptr::null_mut());
    }
}

static HANDLER: AtomicPtr<()> = AtomicPtr::new(ptr::null_mut());
static mut SEGV: MaybeUninit<libc::sigaction> = MaybeUninit::zeroed();
static mut BUS: MaybeUninit<libc::sigaction> = MaybeUninit::zeroed();

// A guard page faults as SIGBUS on Darwin and SIGSEGV on Linux. If the
// callback returns, the fault was elsewhere and the old action takes it.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_on_signal(signal: i32, info: *mut libc::siginfo_t, _: *mut c_void) {
    unsafe {
        let handler: fn(usize) = mem::transmute(HANDLER.load(Ordering::Acquire));
        handler((*info).si_addr() as usize);
        let old = if signal == libc::SIGBUS {
            &raw const BUS
        } else {
            &raw const SEGV
        };
        libc::sigaction(signal, old.cast(), ptr::null_mut());
    }
}

pub(crate) unsafe fn catch_faults(handler: fn(usize)) {
    if !HANDLER.swap(handler as *mut (), Ordering::AcqRel).is_null() {
        return;
    }
    unsafe {
        let mut action: libc::sigaction = mem::zeroed();
        action.sa_sigaction = idris_rt_on_signal as *const () as libc::sighandler_t;
        action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaction(libc::SIGSEGV, &action, (&raw mut SEGV).cast());
        libc::sigaction(libc::SIGBUS, &action, (&raw mut BUS).cast());
    }
}
