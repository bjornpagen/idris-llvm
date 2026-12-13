// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{Hooks, Runtime, Launch, Start, batch::Locality, open};
use core::ptr::null_mut;

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Request {
    pub workers: u32,
    pub minimum: u32,
    pub auto_limit: u32,
    pub placement: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Admission {
    pub requested: u32,
    pub available: u32,
    pub physical: u32,
    pub admitted: u32,
    pub bound: u32,
    pub refusal: u32,
    pub placement: u32,
    pub error: i32,
    pub quota_us: u64,
    pub period_us: u64,
}

impl Admission {
    pub fn reason(&self) -> &'static str {
        match self.refusal {
            0 => "admitted",
            1 => "unknown worker placement",
            2 => "requested width exceeds the permitted physical core count",
            3 => "requested width exceeds the CPU quota",
            4 => "insufficient simultaneous participants",
            5 => "physical placement unavailable",
            6 => "cannot allocate shard resources",
            7 => "invalid worker stack size",
            8 => "worker affinity refused",
            9 => "worker creation failed",
            10 => "worker initialization failed",
            _ => "missing program entry",
        }
    }
}

pub(super) struct Plan {
    pub(super) count: u32,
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

impl Plan {
    pub(super) fn locality(&self, id: u32) -> Locality {
        #[cfg(target_os = "linux")]
        if let Some(p) = &self.placement {
            return p.locality(id, self.count);
        }
        let _ = id;
        Locality::floating(self.count)
    }

    fn discover(request: Request) -> Result<Self, Admission> {
        let mut report = Admission { requested: request.workers, ..Admission::default() };
        let automatic = request.workers == 0;
        let physical = request.placement == 0;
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
            hardware.filter(|p| p.verified() && physical)
        };
        let count = if automatic {
            let available = report.available;
            if request.auto_limit == 0 { available } else { available.min(request.auto_limit) }
        } else {
            request.workers
        };
        report.refusal = match request.placement {
            0 if count > report.physical => 2,
            0 if report.period_us != 0 && count > report.available => 3,
            0 | 1 if count < request.minimum.max(1) => 4,
            #[cfg(target_os = "linux")]
            0 if !automatic && count > 1 && placement.is_none() => 5,
            0 | 1 => 0,
            _ => 1,
        };
        if report.refusal != 0 {
            return Err(report);
        }
        // Darwin scheduling is advisory. Linux advertises a bound placement
        // only after every affinity call and worker startup has succeeded.
        report.placement = if physical { 0 } else { 1 };
        #[cfg(target_os = "linux")]
        if physical && placement.is_none() {
            report.placement = 2;
        }
        Ok(Self {
            count,
            report,
            #[cfg(target_os = "linux")]
            placement,
        })
    }

    pub(super) fn fail(&mut self, refusal: u32, error: i32) {
        self.report.refusal = refusal;
        self.report.error = error;
    }
}

/// Check a grant without starting any workers or changing caller affinity.
pub fn budget(request: Request) -> Result<u32, Admission> {
    Plan::discover(request).map(|p| p.count)
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_shard_default_count() -> u32 {
    budget(Request::default()).unwrap_or(1)
}

#[unsafe(no_mangle)]
pub extern "C" fn idris_rt_shard_physical_count() -> u32 {
    Plan::discover(Request::default()).map_or_else(|a| a.physical, |p| p.report.physical)
}

pub(super) fn start(request: Request, hooks: Hooks, launch: Launch) -> Result<(*mut Runtime, Admission), Admission> {
    let mut plan = Plan::discover(request)?;
    plan.report.refusal = 6;
    let rt = open(&mut plan, hooks, launch).ok_or(plan.report)?;
    plan.report.refusal = 0;
    plan.report.admitted = plan.count;
    Ok((rt, plan.report))
}

unsafe fn expose(request: *const Request, hooks: *const Hooks, report: *mut Admission, entry: Option<Start>) -> *mut Runtime {
    let request = unsafe { request.as_ref() }.copied().unwrap_or_default();
    let config = unsafe { hooks.as_ref() }.copied().unwrap_or_default();
    let launch = entry.map_or(Launch::Batch, Launch::Native);
    let (rt, response) = start(request, config, launch).unwrap_or_else(|a| (null_mut(), a));
    if !report.is_null() {
        unsafe { report.write(response) };
    }
    rt
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_admit(request: *const Request, hooks: *const Hooks, report: *mut Admission) -> *mut Runtime {
    unsafe { expose(request, hooks, report, None) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_domain(request: *const Request, hooks: *const Hooks, report: *mut Admission, entry: Option<Start>) -> *mut Runtime {
    if entry.is_none() {
        if !report.is_null() {
            unsafe { report.write(Admission { refusal: 11, ..Admission::default() }) };
        }
        return null_mut();
    }
    unsafe { expose(request, hooks, report, entry) }
}

// An embedding caller can dispatch from different threads. Its participation
// does not grant the runtime authority to bind the calling process to a CPU.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn idris_rt_shard_open(workers: u32, hooks: *const Hooks) -> *mut Runtime {
    let request = Request { workers, placement: 1, ..Request::default() };
    unsafe { expose(&request, hooks, null_mut(), None) }
}
