// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Start on the baseline CPU. Attach the entry shard to the common heap
//! before dispatching generated code on its bounded stack.

use crate::{
    end, memory,
    platform::{self, PAGE},
    strings::{self, Str},
};
use core::{
    ffi::{CStr, c_char, c_void},
    ptr,
    sync::atomic::{AtomicUsize, Ordering},
};

#[path = "entry/layout.rs"]
mod layout;
use layout::{Built, Plan, Program};

#[path = "reactor/native/activity.rs"]
mod activity;
pub(crate) use activity::Activity;

unsafe extern "C" {
    static idris_rt_cpu_names: [*const c_char; 64];
}

static mut ARG_COUNT: i32 = 0;
static mut ARGS: *const *const c_char = ptr::null();

// Only live async imports register a completion hook. Keeping the reference
// in that archive member lets the static linker omit the whole reactor.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_activity() -> *mut Activity {
    let local = platform::local::registered().cast::<memory::Local>();
    if local.is_null() { ptr::null_mut() } else { unsafe { &raw mut (*local).activity } }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_reactor_install(reactor: *mut c_void, finish: unsafe extern "C" fn()) {
    unsafe {
        let local = memory::current();
        (*local).activity.endpoint = reactor;
        (*local).cleanup = Some(finish);
    }
}

pub(crate) unsafe fn argument_count() -> i64 {
    unsafe { ARG_COUNT as i64 }
}

pub(crate) unsafe fn argument(i: i64) -> *const Str {
    unsafe {
        if i < 0 || i >= argument_count() {
            return strings::alloc(0, 0);
        }
        let text = CStr::from_ptr(*ARGS.add(i as usize)).to_bytes();
        strings::decode_utf8(text.as_ptr(), text.len())
    }
}

pub(crate) fn cpu_name(bit: usize) -> Option<&'static [u8]> {
    let name = unsafe { idris_rt_cpu_names[bit] };
    if name.is_null() {
        None
    } else {
        Some(unsafe { CStr::from_ptr(name).to_bytes() })
    }
}

// The standalone tool runner uses the features selected for its libraries.
// LLVM processes toggles left to right, with the last occurrence winning.
fn tool_features() -> u64 {
    let mut bits = 0;
    for item in env!("IDRIS_RT_PROGRAM_CPU_FEATURES").split(',') {
        let Some((&sign, name)) = item.as_bytes().split_first() else {
            continue;
        };
        for i in 0..64 {
            if cpu_name(i) == Some(name) {
                if sign == b'+' {
                    bits |= 1 << i;
                } else {
                    bits &= !(1 << i);
                }
                break;
            }
        }
    }
    bits
}

fn check_machine(features: u64) {
    let system = platform::system_page_size();
    if system != PAGE {
        end::wrong_page(PAGE, system);
    }
    let missing = features & !platform::cpu_features();
    if missing != 0 {
        end::missing_features(missing);
    }
}

type Run = extern "C" fn(*mut c_void);

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_domain_stack() -> u64 {
    unsafe { (*memory::current()).stack_bytes as u64 }
}

struct Task {
    run: Run,
    arg: *mut c_void,
    stack_bytes: usize,
    signal: *mut u8,
    signal_size: usize,
    low: usize,
    high: usize,
}

// Signal handlers only need the bounds, not a borrow of the runner's stack.
static LOW: AtomicUsize = AtomicUsize::new(0);
static HIGH: AtomicUsize = AtomicUsize::new(0);

fn fault(address: usize) {
    if address < HIGH.load(Ordering::Acquire) && address >= LOW.load(Ordering::Relaxed) {
        end::stack_exhausted();
    }
}

extern "C" fn task_main(arg: *mut c_void) -> *mut c_void {
    let task = unsafe { &*arg.cast::<Task>() };
    unsafe { platform::use_signal_stack(task.signal, task.signal_size) };
    LOW.store(task.low, Ordering::Relaxed);
    HIGH.store(task.high, Ordering::Release);
    if unsafe { memory::idris_rt_reactor_attach() } != 0 {
        end::oom()
    }
    unsafe {
        let local = memory::current();
        (*local).stack_bytes = task.stack_bytes;
        (*local).io.claim_process();
    }
    (task.run)(task.arg);
    unsafe { memory::detach() };
    HIGH.store(0, Ordering::Release);
    ptr::null_mut()
}

fn pages(n: usize) -> Option<usize> {
    n.checked_next_multiple_of(PAGE)
}

unsafe fn run(run: Run, arg: *mut c_void, plan: &Plan, limit: usize) -> Option<()> {
    if !unsafe { memory::initialise(limit) } {
        return None;
    }
    let outside = crate::OUTSIDE;
    let guard = pages(plan.frame.max(1))?;
    let stack = pages(
        plan.stack
            .checked_add(outside)?
            .checked_add(platform::thread_stack_minimum())?,
    )?;
    let signal = pages(
        plan.signal
            .checked_add(outside)?
            .checked_add(platform::signal_stack_minimum())?,
    )?;
    let region = guard
        .checked_mul(2)?
        .checked_add(stack)?
        .checked_add(signal)?;
    let base = unsafe { memory::reserve_first(region) };
    if base.is_null() {
        return None;
    }
    unsafe {
        let stack_low = base.add(guard);
        let signal_low = stack_low.add(stack + guard);
        let ran = platform::commit(stack_low, stack) && platform::commit(signal_low, signal) && {
            platform::catch_faults(fault);
            let mut task = Task {
                run,
                arg,
                stack_bytes: stack,
                signal: signal_low,
                signal_size: signal,
                low: base.addr(),
                high: stack_low.addr(),
            };
            platform::run_thread(task_main, (&raw mut task).cast(), stack_low, stack)
        };
        memory::drain();
        platform::release(base, region);
        ran.then_some(())
    }
}

extern "C" fn body(arg: *mut c_void) {
    unsafe {
        let program = &*arg.cast::<Program>();
        (program.body)();
        #[cfg(idris_rt_checked)]
        (program.release_cells)();
    }
}

#[cfg_attr(idris_rt_checked, unsafe(export_name = "idris_rt_launch_checked"))]
#[cfg_attr(not(idris_rt_checked), unsafe(no_mangle))]
unsafe extern "C" fn idris_rt_launch(
    program: *const Program,
    argc: i32,
    argv: *const *const c_char,
    built: *const Built,
) -> ! {
    unsafe {
        let built = &*built;
        end::name(built.name, built.name_len);
        check_machine((*program).required);
        ARG_COUNT = argc;
        ARGS = argv;
        platform::ignore_broken_pipes();
        if run(
            body,
            program.cast_mut().cast(),
            &built.plan,
            platform::commit_limit(),
        )
        .is_none()
        {
            end::oom();
        }
        #[cfg(idris_rt_checked)]
        {
            let held = memory::cells_held();
            if held != 0 {
                end::cells_leaked(held);
            }
        }
        end::exit(0)
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_run_on_stack(
    f: Run,
    arg: *mut c_void,
    plan: *const Plan,
    name: *const u8,
    n: usize,
) -> i32 {
    unsafe {
        end::name(name, n);
        check_machine(tool_features());
        run(f, arg, &*plan, usize::MAX).is_none() as i32
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_commit_limit(root: *const c_char) -> usize {
    unsafe { platform::cgroup_limit(root) }
}
