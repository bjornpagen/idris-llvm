// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Run independent compiler jobs, each an ordered chain of argv invocations.
//! Counts are decimal followed by ':'. Strings count Unicode scalars,
//! matching Idris String.length regardless of encoded byte width.

mod hash;
#[path = "../shard/report.rs"]
mod report;

use crate::{
    memory,
    platform::{
        Access,
        children::{Child, File, Queue},
    },
    strings::{self, Str},
};
use alloc::{format, string::String, vec, vec::Vec};
use core::{ptr, slice, str};
use hash::Hash;
use report::Admission;

struct Step<'a> {
    output: &'a str,
    errors: &'a str,
    args: Vec<&'a str>,
}

struct Job<'a> {
    label: &'a str,
    log: &'a str,
    fingerprint: Option<(Hash, &'a str)>,
    steps: Vec<Step<'a>>,
}

struct Fields<'a>(&'a str);

impl<'a> Fields<'a> {
    fn count(&mut self) -> Result<usize, &'static str> {
        let (digits, rest) = self.0.split_once(':').ok_or("missing count")?;
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid count");
        }
        self.0 = rest;
        digits.parse().map_err(|_| "invalid count")
    }

    fn text(&mut self) -> Result<&'a str, &'static str> {
        let n = self.count()?;
        let mut chars = self.0.chars();
        if n > 0 {
            chars.nth(n - 1).ok_or("truncated string")?;
        }
        let text = &self.0[..self.0.len() - chars.as_str().len()];
        self.0 = chars.as_str();
        Ok(text)
    }

    // Grow only as complete records arrive. A count alone allocates nothing.
    fn list<T>(
        &mut self,
        parse: impl Fn(&mut Self) -> Result<T, &'static str>,
    ) -> Result<Vec<T>, &'static str> {
        let count = self.count()?;
        if count == 0 {
            return Err("empty job, step or argument list");
        }
        let mut values = Vec::new();
        for _ in 0..count {
            values.push(parse(self)?);
        }
        Ok(values)
    }

    fn args(&mut self) -> Result<Vec<&'a str>, &'static str> {
        let args = self.list(Self::text)?;
        if args[0].is_empty() {
            return Err("empty executable");
        }
        Ok(args)
    }

    fn step(&mut self) -> Result<Step<'a>, &'static str> {
        let output = self.text()?;
        let errors = self.text()?;
        let args = self.args()?;
        Ok(Step {
            output,
            errors,
            args,
        })
    }

    // Only a cache-enabled request has ordered environment inputs.
    fn seed(&mut self) -> Result<Option<Hash>, String> {
        let text = self.text()?;
        if text.is_empty() {
            return Ok(None);
        }
        let mut seed = Hash::parse(text)?;
        for _ in 0..self.count()? {
            let path = self.text()?;
            seed = seed
                .file(path)
                .map_err(|e| format!("cannot hash {path}: {e}"))?;
        }
        Ok(Some(seed))
    }

    fn job(&mut self, seed: Option<Hash>) -> Result<Job<'a>, &'static str> {
        let label = self.text()?;
        let log = self.text()?;
        if log.is_empty() {
            return Err("missing job log");
        }
        // The built object has no per-CGU frame sidecar.
        let fingerprint = match self.text()? {
            "" => None,
            path => Some((seed.ok_or("hash path without cache seed")?, path)),
        };
        Ok(Job {
            label,
            log,
            fingerprint,
            steps: self.list(Self::step)?,
        })
    }
}

type Failure = (i32, String);

fn file_error(path: &str, error: i32) -> Failure {
    (1, format!("{path}: OS error {error}"))
}

fn redirect(path: &str) -> Result<Option<File>, Failure> {
    if path.is_empty() {
        return Ok(None);
    }
    File::open(Access::Truncate, path)
        .map(Some)
        .map_err(|e| file_error(path, e))
}

fn launch(
    queue: &Queue,
    args: &[&str],
    input: &str,
    output: &File,
    errors: &File,
) -> Result<Child, Failure> {
    let path = if input.is_empty() { "/dev/null" } else { input };
    let input = File::open(Access::Read, path).map_err(|e| file_error(path, e))?;
    queue
        .spawn(args, [input.0, output.0, errors.0])
        .map_err(|e| {
            (
                if e == libc::ENOENT { 127 } else { 126 },
                format!("{}: OS error {e}", args[0]),
            )
        })
}

fn command(mut fields: Fields<'_>) -> Result<String, String> {
    let label = fields.text()?;
    let input = fields.text()?;
    let args = fields.args()?;
    if !fields.0.is_empty() {
        return Err("trailing bytes after command".into());
    }
    let mut queue =
        Queue::new(None).map_err(|e| format!("compiler completion queue: OS error {e}"))?;
    let capture = File::capture().map_err(|e| format!("cannot capture {label}: OS error {e}"))?;
    let child = launch(&queue, &args, input, &capture, &capture)
        .map_err(|(code, cause)| format!("{label} failed (exit {code}): {cause}"))?;
    let (_, code) = queue
        .wait(&mut vec![(child, ())])
        .map_err(|e| format!("compiler wait: OS error {e}"))?;
    let out = capture
        .read_all()
        .map_err(|e| format!("cannot read {label}: OS error {e}"))?;
    if code == 0 {
        Ok(out)
    } else {
        Err(format!("{label} failed (exit {code}): {}", out.trim()))
    }
}

struct Chain<'a> {
    index: usize,
    job: &'a Job<'a>,
    steps: slice::Iter<'a, Step<'a>>,
    logs: Vec<&'a str>,
    log: Option<File>,
}

impl<'a> Chain<'a> {
    fn new(index: usize, job: &'a Job<'a>) -> Self {
        Self {
            index,
            job,
            steps: job.steps.iter(),
            logs: Vec::new(),
            log: None,
        }
    }
    fn advance(&mut self, queue: &Queue) -> Result<Option<Child>, Failure> {
        let Some(step) = self.steps.next() else {
            return Ok(None);
        };
        let log = match &self.log {
            Some(log) => log,
            None => {
                let path = self.job.log;
                let file = File::open(Access::Truncate, path).map_err(|e| file_error(path, e))?;
                self.logs.push(path);
                self.log.insert(file)
            }
        };
        let output = redirect(step.output)?;
        let errors = redirect(step.errors)?;
        if errors.is_some() {
            self.logs.push(step.errors);
        }
        launch(
            queue,
            &step.args,
            "",
            output.as_ref().unwrap_or(log),
            errors.as_ref().unwrap_or(log),
        )
        .map(Some)
    }
    fn finish(self, status: Result<(), Failure>) -> Result<Option<Hash>, String> {
        status
            .and_then(|()| {
                self.job
                    .fingerprint
                    .map(|(seed, path)| seed.file(path).map_err(|e| file_error(path, e)))
                    .transpose()
            })
            .map_err(|(code, cause)| {
                let mut message = format!("{} failed (exit {code}): ", self.job.label);
                for path in self.logs {
                    let text =
                        File::contents(path).unwrap_or_else(|e| format!("{path}: OS error {e}"));
                    message.push_str(&text);
                    if !text.is_empty() && !text.ends_with('\n') {
                        message.push('\n');
                    }
                }
                message.push_str(&cause);
                if !message.ends_with('\n') {
                    message.push('\n');
                }
                message
            })
    }
}

fn wait_error(e: i32) -> String {
    if e == libc::ETIMEDOUT {
        "job deadline expired".into()
    } else {
        format!("compiler wait: OS error {e}")
    }
}

fn supervise(
    jobs: &[Job<'_>],
    width: usize,
    seed: Option<Hash>,
    timeout: Option<u64>,
) -> Result<String, String> {
    let mut queue =
        Queue::new(timeout).map_err(|e| format!("compiler completion queue: OS error {e}"))?;
    let mut active = Vec::new();
    let mut outcomes = vec![None; jobs.len()];
    let mut waiting = jobs.iter().enumerate().map(|(i, job)| Chain::new(i, job));
    let mut resumed = None;
    loop {
        while active.len() < width {
            let Some(mut chain) = resumed.take().or_else(|| waiting.next()) else {
                break;
            };
            queue.remaining().map_err(wait_error)?;
            let i = chain.index;
            match chain.advance(&queue) {
                Ok(Some(child)) => active.push((child, chain)),
                Ok(None) => outcomes[i] = Some(chain.finish(Ok(()))),
                Err(error) => outcomes[i] = Some(chain.finish(Err(error))),
            }
        }
        if active.is_empty() {
            break;
        }
        let (chain, code) = queue.wait(&mut active).map_err(wait_error)?;
        if code == 0 {
            resumed = Some(chain)
        } else {
            let i = chain.index;
            outcomes[i] = Some(chain.finish(Err((code, String::new()))));
        }
    }
    let mut failures = String::new();
    let mut hashes = Vec::new();
    for outcome in outcomes {
        match outcome.ok_or("incomplete job dispatch")? {
            Ok(hash) => hashes.extend(hash),
            Err(detail) => failures.push_str(&detail),
        }
    }
    if !failures.is_empty() {
        return Err(failures);
    }
    Ok(seed.map_or_else(String::new, |s| s.report(&hashes)))
}

unsafe extern "C" {
    fn idris_rt_tool_budget(workers: u32) -> Admission;
}

fn run(request: &str) -> Result<String, String> {
    if request.as_bytes().contains(&0) {
        return Err("NUL in command".into());
    }
    if let Some(rest) = request.strip_prefix('C') {
        return command(Fields(rest));
    }
    let mut fields = Fields(request.strip_prefix('B').ok_or("unknown process request")?);
    let workers = u32::try_from(fields.count()?).map_err(|_| "invalid worker count")?;
    if workers == 0 {
        return Err("empty CPU grant".into());
    }
    let timeout = match fields.text()? {
        "" => None,
        ms => Some(ms.parse().map_err(|_| "invalid timeout")?),
    };
    let seed = fields.seed()?;
    let jobs = fields.list(|f| f.job(seed))?;
    if !fields.0.is_empty() {
        return Err("trailing bytes after job list".into());
    }
    let grant = budget(workers).map_err(|e| format!("invalid inherited CPU mask: {e}"))?;
    if grant.refusal != 0 {
        return Err(format!(
            "{} (requested {}, available {}, physical {}, bound {}, error {})",
            grant.reason(), grant.requested, grant.available, grant.physical, grant.bound, grant.error
        ));
    }
    supervise(&jobs, grant.admitted as usize, seed, timeout)
}

// A native compiler may already own a bound primary shard. Observe and lend
// the original launch mask for discovery and spawn only.
fn budget(n: u32) -> Result<Admission, i32> {
    #[cfg(target_os = "linux")]
    unsafe {
        crate::platform::local::with_child_cpus(|| Ok(idris_rt_tool_budget(n)))
    }
    #[cfg(not(target_os = "linux"))]
    unsafe {
        Ok(idris_rt_tool_budget(n))
    }
}

#[unsafe(no_mangle)]
extern "C" fn idris_rt_io_grant() -> i64 {
    let e = unsafe { memory::idris_rt_reactor_attach() };
    if e != 0 {
        return -i64::from(e);
    }
    match budget(0) {
        Ok(capacity) if capacity.refusal == 0 => i64::from(capacity.available),
        Ok(grant) => -i64::from(if grant.error == 0 { libc::EINVAL } else { grant.error }),
        Err(e) => -i64::from(e),
    }
}

fn dispatch(request: &str) -> String {
    match run(request) {
        Ok(output) => format!("+{output}"),
        Err(error) => format!("!{error}"),
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_jobs(text: *const Str) -> *const Str {
    let input =
        unsafe { str::from_utf8_unchecked(slice::from_raw_parts(Str::data(text), (*text).bytes)) };
    let result = dispatch(input);
    unsafe { strings::decode_utf8(result.as_ptr(), result.len()) }
}

// The hosted caller owns exactly one contiguous result until it copies all
// bytes. No Scheme address is kept by a child or retained across calls.
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_chez_jobs(input: *const u8, len: usize) -> *mut u8 {
    if unsafe { memory::idris_rt_reactor_attach() } != 0 {
        return ptr::null_mut();
    }
    let Ok(input) = str::from_utf8(unsafe { slice::from_raw_parts(input, len) }) else {
        return ptr::null_mut();
    };
    let result = dispatch(input);
    unsafe {
        let out = memory::allocate(result.len() + size_of::<usize>());
        out.cast::<usize>().write(result.len());
        ptr::copy_nonoverlapping(result.as_ptr(), out.add(size_of::<usize>()), result.len());
        out
    }
}
