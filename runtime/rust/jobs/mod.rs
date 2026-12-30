// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Run independent compiler jobs, each an ordered chain of argv invocations.

#[path = "../shard/report.rs"]
mod report;

use crate::{
    memory,
    platform::{Access, children::{Child, File, Queue}},
    strings::{self, Str},
};
use alloc::{format, string::String, vec, vec::Vec};
use core::{fmt::Write, ptr, slice, str};
use report::Admission;

struct Step<'a> { output: &'a str, errors: &'a str, args: Vec<&'a str> }
struct Job<'a> { label: &'a str, log: &'a str, steps: Vec<Step<'a>> }
struct Fields<'a>(&'a str);

impl<'a> Fields<'a> {
    fn count(&mut self) -> Result<usize, &'static str> {
        let (digits, rest) = self.0.split_once(':').ok_or("missing count")?;
        if !digits.bytes().all(|b| b.is_ascii_digit()) { return Err("invalid count"); }
        self.0 = rest;
        digits.parse().map_err(|_| "invalid count")
    }

    fn text(&mut self) -> Result<&'a str, &'static str> {
        let n = self.count()?;
        let mut chars = self.0.chars();
        if n > 0 { chars.nth(n - 1).ok_or("truncated string")?; }
        let text = &self.0[..self.0.len() - chars.as_str().len()];
        self.0 = chars.as_str();
        Ok(text)
    }

    fn list<T>(&mut self, parse: impl Fn(&mut Self) -> Result<T, &'static str>) -> Result<Vec<T>, &'static str> {
        let count = self.count()?;
        if count == 0 { return Err("empty job, step or argument list"); }
        (0..count).map(|_| parse(self)).collect()
    }

    fn args(&mut self) -> Result<Vec<&'a str>, &'static str> {
        let args = self.list(Self::text)?;
        if args[0].is_empty() { return Err("empty executable"); }
        Ok(args)
    }

    fn job(&mut self) -> Result<Job<'a>, &'static str> {
        let (label, log) = (self.text()?, self.text()?);
        if log.is_empty() { return Err("missing job log"); }
        let steps = self.list(|f| Ok(Step { output: f.text()?, errors: f.text()?, args: f.args()? }))?;
        Ok(Job { label, log, steps })
    }
}

type Failure = (i32, String);
fn os_err(what: &str, e: i32) -> String { format!("{what}: OS error {e}") }
fn file_error(path: &str, e: i32) -> Failure { (1, os_err(path, e)) }

fn redirect(path: &str) -> Result<Option<File>, Failure> {
    if path.is_empty() { Ok(None) } else { File::open(Access::Truncate, path).map(Some).map_err(|e| file_error(path, e)) }
}

fn launch(queue: &Queue, args: &[&str], input: &str, output: &File, errors: &File) -> Result<Child, Failure> {
    let path = if input.is_empty() { "/dev/null" } else { input };
    let input = File::open(Access::Read, path).map_err(|e| file_error(path, e))?;
    queue.spawn(args, [input.0, output.0, errors.0])
        .map_err(|e| (if e == libc::ENOENT { 127 } else { 126 }, os_err(args[0], e)))
}

fn command_with_stats(mut fields: Fields<'_>, with_stats: bool) -> Result<String, String> {
    let (label, input, args) = (fields.text()?, fields.text()?, fields.args()?);
    if !fields.0.is_empty() { return Err("trailing bytes after command".into()); }
    let mut queue = Queue::new(None).map_err(|e| os_err("compiler completion queue", e))?;
    let capture = File::capture().map_err(|e| os_err(&format!("cannot capture {label}"), e))?;
    let child = launch(&queue, &args, input, &capture, &capture)
        .map_err(|(code, cause)| format!("{label} failed (exit {code}): {cause}"))?;
    let (_, stats) = queue.wait(&mut vec![(child, ())]).map_err(|e| os_err("compiler wait", e))?;
    let out = capture.read_all().map_err(|e| os_err(&format!("cannot read {label}"), e))?;
    if stats.exit_code != 0 { return Err(format!("{label} failed (exit {}): {}", stats.exit_code, out.trim())); }
    Ok(if with_stats { format!("{stats}\n{out}") } else { out })
}

struct Chain<'a> { index: usize, next_step: usize, job: &'a Job<'a>, logs: Vec<&'a str>, log: Option<File> }

impl<'a> Chain<'a> {
    fn advance(&mut self, queue: &Queue) -> Result<Option<(usize, Child)>, Failure> {
        let Some(step) = self.job.steps.get(self.next_step) else { return Ok(None) };
        let step_idx = self.next_step;
        self.next_step += 1;
        if self.log.is_none() {
            self.log = Some(File::open(Access::Truncate, self.job.log).map_err(|e| file_error(self.job.log, e))?);
            self.logs.push(self.job.log);
        }
        let log = self.log.as_ref().unwrap();
        let (output, errors) = (redirect(step.output)?, redirect(step.errors)?);
        if errors.is_some() { self.logs.push(step.errors); }
        launch(queue, &step.args, "", output.as_ref().unwrap_or(log), errors.as_ref().unwrap_or(log))
            .map(|child| Some((step_idx, child)))
    }
    fn failure(self, (code, cause): Failure) -> String {
        let mut msg = format!("{} failed (exit {code}): ", self.job.label);
        for path in self.logs {
            let text = File::contents(path).unwrap_or_else(|e| os_err(path, e));
            msg.push_str(&text);
            if !text.is_empty() && !text.ends_with('\n') { msg.push('\n'); }
        }
        msg.push_str(&cause);
        if !msg.ends_with('\n') { msg.push('\n'); }
        msg
    }
}

fn wait_error(e: i32) -> String {
    if e == libc::ETIMEDOUT { "job deadline expired".into() } else { os_err("compiler wait", e) }
}

fn supervise(jobs: &[Job<'_>], width: usize, timeout: Option<u64>, with_stats: bool) -> Result<String, String> {
    let mut queue = Queue::new(timeout).map_err(|e| os_err("compiler completion queue", e))?;
    let (mut active, mut failed, mut receipts) = (Vec::new(), vec![None; jobs.len()], Vec::new());
    let mut waiting = jobs.iter().enumerate().map(|(index, job)| Chain { index, next_step: 0, job, logs: Vec::new(), log: None });
    let mut resumed = None;
    loop {
        while active.len() < width {
            let Some(mut chain) = resumed.take().or_else(|| waiting.next()) else { break };
            queue.remaining().map_err(wait_error)?;
            let i = chain.index;
            match chain.advance(&queue) {
                Ok(Some((step_idx, child))) => active.push((child, (step_idx, chain))),
                Ok(None) => {}
                Err(error) => failed[i] = Some(chain.failure(error)),
            }
        }
        if active.is_empty() { break; }
        let ((step_idx, chain), stats) = queue.wait(&mut active).map_err(wait_error)?;
        if with_stats { receipts.push((chain.index, step_idx, stats)); }
        if stats.exit_code == 0 { resumed = Some(chain); }
        else { let i = chain.index; failed[i] = Some(chain.failure((stats.exit_code, String::new()))); }
    }
    let failures: String = failed.into_iter().flatten().collect();
    if !failures.is_empty() { return Err(failures); }
    if !with_stats { return Ok(String::new()); }
    let mut out = format!("{}\n", receipts.len());
    for (job_idx, step_idx, s) in receipts { let _ = writeln!(out, "{job_idx} {step_idx} {s}"); }
    Ok(out)
}

unsafe extern "C" { fn idris_rt_tool_budget(workers: u32) -> Admission; }

fn run(request: &str) -> Result<String, String> {
    if request.as_bytes().contains(&0) { return Err("NUL in command".into()); }
    if let Some(rest) = request.strip_prefix('C') { return command_with_stats(Fields(rest), false); }
    if let Some(rest) = request.strip_prefix('D') { return command_with_stats(Fields(rest), true); }
    let (with_stats, body) = if let Some(rest) = request.strip_prefix('T') { (true, rest) }
        else { (false, request.strip_prefix('J').ok_or("unknown process request")?) };
    let mut fields = Fields(body);
    let workers = u32::try_from(fields.count()?).map_err(|_| "invalid worker count")?;
    if workers == 0 { return Err("empty CPU grant".into()); }
    let timeout = match fields.text()? { "" => None, ms => Some(ms.parse().map_err(|_| "invalid timeout")?) };
    let jobs = fields.list(Fields::job)?;
    if !fields.0.is_empty() { return Err("trailing bytes after job list".into()); }
    let grant = budget(workers).map_err(|e| format!("invalid inherited CPU mask: {e}"))?;
    if grant.refusal != 0 {
        return Err(format!("{} (requested {}, available {}, physical {}, bound {}, error {})",
            grant.reason(), grant.requested, grant.available, grant.physical, grant.bound, grant.error));
    }
    supervise(&jobs, grant.admitted as usize, timeout, with_stats)
}

fn budget(n: u32) -> Result<Admission, i32> {
    unsafe { crate::platform::local::with_child_cpus(|| Ok(idris_rt_tool_budget(n))) }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_grant() -> i64 {
    let e = unsafe { memory::idris_rt_reactor_attach() };
    if e != 0 { return -i64::from(e); }
    match budget(0) {
        Ok(capacity) if capacity.refusal == 0 => i64::from(capacity.available),
        Ok(grant) => -i64::from(if grant.error == 0 { libc::EINVAL } else { grant.error }),
        Err(e) => -i64::from(e),
    }
}

fn dispatch(request: &str) -> String {
    match run(request) { Ok(output) => format!("+{output}"), Err(error) => format!("!{error}") }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_jobs(text: *const Str) -> *const Str {
    let result = dispatch(unsafe { str::from_utf8_unchecked(Str::as_bytes(text)) });
    unsafe { strings::decode_utf8(result.as_ptr(), result.len()) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_jobs(input: *const u8, len: usize) -> *mut u8 {
    if unsafe { memory::idris_rt_reactor_attach() } != 0 { return ptr::null_mut(); }
    let Ok(input) = str::from_utf8(unsafe { slice::from_raw_parts(input, len) }) else { return ptr::null_mut() };
    let result = dispatch(input);
    unsafe {
        let out = memory::allocate(result.len() + size_of::<usize>());
        out.cast::<usize>().write(result.len());
        ptr::copy_nonoverlapping(result.as_ptr(), out.add(size_of::<usize>()), result.len());
        out
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_physical_link() -> i64 { 1 }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_physical_input(x: u64) -> u64 { x }
#[unsafe(no_mangle)]
extern "C" fn idris_rt_physical_reply(_: i64, _: i64, _: u64, _: u64, _: *mut u8) -> i64 { 0 }
