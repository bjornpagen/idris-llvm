// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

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
            12 => "nonzero reserved worker request field",
            _ => "missing program entry",
        }
    }
}
