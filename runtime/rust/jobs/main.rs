// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Run independent compiler jobs, each an ordered chain of argv invocations.
//! IJ2 counts are decimal followed by ':'. Strings count Unicode scalars,
//! matching Idris String.length regardless of encoded byte width.

mod hash;

use hash::Hash;
use idris_rt_shard::{Request, budget, children};
use std::{
    collections::BTreeMap,
    env,
    fs::{self, File},
    io::{self, Write},
    os::unix::process::ExitStatusExt,
    process::{Child, Command, ExitCode, ExitStatus, Stdio},
};

struct Step<'a> {
    input: &'a str,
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

    fn step(&mut self) -> Result<Step<'a>, &'static str> {
        let input = self.text()?;
        let output = self.text()?;
        let errors = self.text()?;
        let args = self.list(Self::text)?;
        if args[0].is_empty() {
            return Err("empty executable");
        }
        Ok(Step { input, output, errors, args })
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
            seed = seed.file(path).map_err(|e| format!("cannot hash {path}: {e}"))?;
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
        Ok(Job { label, log, fingerprint, steps: self.list(Self::step)? })
    }
}

type Failure = (i32, String);

fn file_error(path: &str, reason: io::Error) -> Failure {
    (1, format!("{path}: {reason}"))
}

fn redirect(path: &str, log: &File) -> Result<File, Failure> {
    if path.is_empty() {
        log.try_clone().map_err(|e| file_error("job log", e))
    } else {
        File::create(path).map_err(|e| file_error(path, e))
    }
}

type Outcome = Result<Option<Hash>, Vec<u8>>;

struct Chain<'a> {
    index: usize,
    job: &'a Job<'a>,
    steps: std::slice::Iter<'a, Step<'a>>,
    logs: Vec<&'a str>,
    log: Option<File>,
}

impl<'a> Chain<'a> {
    fn new(index: usize, job: &'a Job<'a>) -> Self {
        Self { index, job, steps: job.steps.iter(), logs: Vec::new(), log: None }
    }

    fn advance(&mut self) -> Result<Option<Child>, Failure> {
        if let Some(step) = self.steps.next() {
            let log = match &self.log {
                Some(file) => file,
                None => {
                    let file = File::create(self.job.log).map_err(|e| file_error(self.job.log, e))?;
                    self.logs.push(self.job.log);
                    self.log.insert(file)
                }
            };
            let input = if step.input.is_empty() {
                Stdio::null()
            } else {
                File::open(step.input).map_err(|e| file_error(step.input, e))?.into()
            };
            let output = redirect(step.output, log)?;
            let errors = redirect(step.errors, log)?;
            // An earlier failing step must never pick up a stale warning file.
            if !step.errors.is_empty() {
                self.logs.push(step.errors);
            }
            let program = step.args[0];
            let child = Command::new(program)
                .args(&step.args[1..])
                .stdin(input)
                .stdout(output)
                .stderr(errors)
                .spawn()
                .map_err(|e| {
                    let code = if e.kind() == io::ErrorKind::NotFound { 127 } else { 126 };
                    (code, format!("{program}: {e}"))
                })?;
            Ok(Some(child))
        } else {
            Ok(None)
        }
    }

    fn finish(self, status: Result<(), Failure>) -> Outcome {
        status.and_then(|()| self.job.fingerprint
            .map(|(seed, path)| seed.file(path).map_err(|e| file_error(path, e)))
            .transpose()
        ).map_err(|(code, cause)| {
            let mut detail = format!("{} failed (exit {code}): ", self.job.label).into_bytes();
            for path in self.logs {
                let bytes = fs::read(path).unwrap_or_else(|e| format!("{path}: {e}").into_bytes());
                detail.extend_from_slice(&bytes);
                if !bytes.is_empty() && !bytes.ends_with(b"\n") {
                    detail.push(b'\n');
                }
            }
            detail.extend_from_slice(cause.as_bytes());
            if !detail.ends_with(b"\n") {
                detail.push(b'\n');
            }
            detail
        })
    }
}

// Pending children borrow CPU slots. No thread waits on a specific
// command. A chain keeps its slot until its last dependent step retires.
fn supervise(jobs: &[Job<'_>], width: usize) -> Result<Vec<Option<Outcome>>, String> {
    let mut active = BTreeMap::new();
    let mut outcomes = vec![None; jobs.len()];
    let mut waiting = jobs.iter().enumerate().map(|(i, job)| Chain::new(i, job));
    let mut resumed = None;
    loop {
        while active.len() < width {
            let Some(mut chain) = resumed.take().or_else(|| waiting.next()) else { break };
            let i = chain.index;
            match chain.advance() {
                Ok(Some(child)) => { active.insert(child.id(), (child, chain)); }
                Ok(None) => outcomes[i] = Some(chain.finish(Ok(()))),
                Err(error) => outcomes[i] = Some(chain.finish(Err(error))),
            }
        }
        if active.is_empty() {
            return Ok(outcomes);
        }
        // This executable owns every process it spawns. Only wait_any
        // reaps them, before a PID can be reused by the next spawn.
        let event = unsafe { children::wait_any() };
        let (chain, status) = match event {
            Ok((pid, raw)) if active.contains_key(&pid) => {
                let (_, chain) = active.remove(&pid).unwrap();
                (chain, ExitStatus::from_raw(raw))
            }
            failure => {
                for (_, (mut child, _)) in active {
                    let _ = child.kill();
                    let _ = child.wait();
                }
                return Err(format!("invalid compiler child completion: {failure:?}"));
            }
        };
        if status.success() {
            resumed = Some(chain);
        } else {
            let code = status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
            let i = chain.index;
            outcomes[i] = Some(chain.finish(Err((code, String::new()))));
        }
    }
}

fn batch(request: &str) -> Result<ExitCode, String> {
    let mut fields = Fields(request.strip_prefix("IJ2\n").ok_or("invalid IJ2 header")?);
    let workers = u32::try_from(fields.count()?).map_err(|_| "invalid worker count")?;
    let seed = fields.seed()?;
    let jobs = fields.list(|f| f.job(seed))?;
    if !fields.0.is_empty() {
        return Err("trailing bytes after job list".into());
    }
    let width = budget(Request { workers, ..Request::default() }).map_err(|report| format!(
        "{} (requested {}, available {}, physical {}, bound {}, error {})",
        report.reason(), report.requested, report.available, report.physical, report.bound, report.error
    ))?;
    let outcomes = supervise(&jobs, width as usize)?;
    let mut stderr = io::stderr().lock();
    let mut status = ExitCode::SUCCESS;
    let mut hashes = Vec::new();
    for outcome in outcomes {
        match outcome.ok_or("incomplete job dispatch")? {
            Ok(hash) => hashes.extend(hash),
            Err(detail) => {
                stderr.write_all(&detail).map_err(|_| "cannot write diagnostics")?;
                status = ExitCode::FAILURE;
            }
        }
    }
    // A failed batch can never publish a partial key.
    if status == ExitCode::SUCCESS && let Some(seed) = seed {
        seed.report(&hashes).map_err(|e| format!("cannot write cache hashes: {e}"))?;
    }
    Ok(status)
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (Some(path), None) = (args.next(), args.next()) else {
        eprintln!("usage: idris-llvm-jobs --grant | <request-file>");
        return ExitCode::from(2);
    };
    if path == "--grant" {
        return match idris_rt_shard::budget(Default::default()) {
            Ok(width) => {
                println!("{width}");
                ExitCode::SUCCESS
            }
            Err(report) => {
                eprintln!("CPU admission failed: {} ({})", report.reason(), report.error);
                ExitCode::from(2)
            }
        };
    }
    let request = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("idris-llvm-jobs: {path:?}: {e}");
            return ExitCode::from(2);
        }
    };
    batch(&request).unwrap_or_else(|e| {
        eprintln!("idris-llvm-jobs: {e}");
        ExitCode::from(2)
    })
}
