// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{Hooks, Runtime, Launch, Start, batch::Locality, open};
use core::{num::NonZeroU32, ptr::null_mut};

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Request {
    pub workers: u32,
    pub minimum: u32,
    pub reserved: u32,
    pub placement: u32,
}

#[path = "report.rs"]
mod report;
pub use report::Admission;

struct Capacity {
    report: Admission,
    #[cfg(target_os = "linux")]
    placement: Option<super::topology::Placement>,
}

pub(super) struct Plan {
    pub(super) count: NonZeroU32,
    pub(super) report: Admission,
    #[cfg(target_os = "linux")]
    pub(super) placement: Option<super::topology::Placement>,
}

#[cfg(target_vendor = "apple")]
fn active(key: &core::ffi::CStr) -> u32 {
    let mut n = 0i32;
    let mut len = size_of::<i32>();
    unsafe {
        if libc::sysctlbyname(key.as_ptr(), (&raw mut n).cast(), &mut len, null_mut(), 0) == 0 && n > 0 {
            n as u32
        } else {
            libc::sysconf(libc::_SC_NPROCESSORS_ONLN).clamp(1, u32::MAX.into()) as u32
        }
    }
}

impl Capacity {
    fn measure() -> Self {
        let mut report = Admission::default();
        #[cfg(target_vendor = "apple")]
        {
            report.physical = active(c"hw.physicalcpu").min(active(c"hw.activecpu"));
            report.available = report.physical.min(active(c"hw.perflevel0.physicalcpu"));
        }
        #[cfg(target_os = "linux")]
        let placement = {
            let hardware = super::topology::Placement::discover();
            let allowed = hardware.as_ref().map_or(1, |p| p.len());
            let (us, period) = super::topology::quota();
            report.quota_us = us;
            report.period_us = period;
            report.physical = allowed;
            report.available = if period > 0 {
                allowed.min(us.div_ceil(period).min(u32::MAX.into()) as u32)
            } else {
                allowed
            };
            hardware.filter(|p| p.verified())
        };
        Self {
            report,
            #[cfg(target_os = "linux")]
            placement,
        }
    }
}

impl Plan {
    pub(super) fn locality(&self, id: u32) -> Locality {
        #[cfg(target_os = "linux")]
        if let Some(p) = &self.placement {
            return p.locality(id, self.count.get());
        }
        let _ = id;
        Locality::floating(self.count.get())
    }

    fn discover(request: Request) -> Result<Self, Admission> {
        let count = request.workers;
        let Some(width) = NonZeroU32::new(count) else {
            return Err(Admission { refusal: 4, ..Admission::default() });
        };
        if request.reserved != 0 {
            return Err(Admission { requested: count, refusal: 12, ..Admission::default() });
        }
        let capacity = Capacity::measure();
        let mut report = Admission { requested: count, ..capacity.report };
        #[cfg(target_os = "linux")]
        let placement = capacity.placement.filter(|_| request.placement == 0);
        report.refusal = match request.placement {
            0 if count > report.physical => 2,
            #[cfg(target_vendor = "apple")]
            0 if count > report.available => 3,
            0 if report.period_us != 0 && count > report.available => 3,
            0 | 1 if count < request.minimum => 4,
            #[cfg(target_os = "linux")]
            0 if count > 1 && placement.is_none() => 5,
            0 | 1 => 0,
            _ => 1,
        };
        if report.refusal != 0 {
            return Err(report);
        }
        // Darwin scheduling is advisory. Linux advertises a bound placement
        // only after every affinity call and worker startup has succeeded.
        report.placement = request.placement;
        #[cfg(target_os = "linux")]
        if request.placement == 0 && placement.is_none() {
            report.placement = 2;
        }
        Ok(Self {
            count: width,
            report,
            #[cfg(target_os = "linux")]
            placement,
        })
    }

    fn discover_tool(workers: u32) -> Result<Self, Admission> {
        let Some(width) = NonZeroU32::new(workers) else {
            return Err(Admission { refusal: 4, ..Admission::default() });
        };
        let capacity = Capacity::measure();
        let mut report = Admission { requested: workers, ..capacity.report };
        report.refusal = if workers > report.physical {
            2
        } else if (cfg!(target_vendor = "apple") || report.period_us != 0) && workers > report.available {
            3
        } else {
            0
        };
        if report.refusal != 0 {
            return Err(report);
        }
        report.placement = 2;
        Ok(Self {
            count: width,
            report,
            #[cfg(target_os = "linux")]
            placement: None,
        })
    }

    pub(super) fn fail(&mut self, refusal: u32, error: i32) {
        self.report.refusal = refusal;
        self.report.error = error;
    }
}

/// Check a grant without starting any workers or changing caller affinity.
pub fn budget(request: Request) -> Result<u32, Admission> {
    Plan::discover(request).map(|p| p.count.get())
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_tool_budget(workers: u32) -> Admission {
    if workers == 0 {
        return Capacity::measure().report;
    }
    match Plan::discover_tool(workers) {
        Ok(plan) => Admission { admitted: plan.count.get(), ..plan.report },
        Err(report) => report,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_shard_physical_count() -> u32 {
    Capacity::measure().report.physical
}

pub(super) fn start(request: Request, hooks: Hooks, launch: Launch) -> Result<(*mut Runtime, Admission), Admission> {
    let mut plan = Plan::discover(request)?;
    plan.report.refusal = 6;
    let rt = open(&mut plan, hooks, launch).ok_or(plan.report)?;
    plan.report.refusal = 0;
    plan.report.admitted = plan.count.get();
    Ok((rt, plan.report))
}

unsafe fn expose(request: *const Request, hooks: *const Hooks, report: *mut Admission, launch: Option<Launch>) -> *mut Runtime {
    // A missing native entry must never select a batch.
    let (rt, response) = match launch {
        Some(mode) => start(unsafe { request.as_ref() }.copied().unwrap_or_default(),
                            unsafe { hooks.as_ref() }.copied().unwrap_or_default(), mode),
        None => Err(Admission { refusal: 11, ..Admission::default() }),
    }.unwrap_or_else(|a| (null_mut(), a));
    if !report.is_null() {
        unsafe { report.write(response) };
    }
    rt
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_admit(request: *const Request, hooks: *const Hooks, report: *mut Admission) -> *mut Runtime {
    unsafe { expose(request, hooks, report, Some(Launch::Batch)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_domain(request: *const Request, hooks: *const Hooks, report: *mut Admission, entry: Option<Start>) -> *mut Runtime {
    unsafe { expose(request, hooks, report, entry.map(Launch::Native)) }
}

// An embedding caller can dispatch from different threads. Its participation
// does not grant the runtime authority to bind the calling process to a CPU.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_open(workers: u32, hooks: *const Hooks) -> *mut Runtime {
    let request = Request { workers, placement: 1, ..Request::default() };
    unsafe { idris_rt_shard_admit(&request, hooks, null_mut()) }
}
