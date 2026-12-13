// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! Run independent compiler jobs, each an ordered chain of argv invocations.
//! IJ2 counts are decimal followed by ':'. Strings count Unicode scalars,
//! matching Idris String.length regardless of encoded byte width.

mod hash;

use hash::Hash;
use idris_rt_shard::Pool;
use std::{
    env,
    fs::{self, File},
    io::{self, Write},
    os::unix::process::ExitStatusExt,
    process::{Command, ExitCode, Stdio},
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

impl<'a> Job<'a> {
    fn run(&self, logs: &mut Vec<&'a str>) -> Result<Option<Hash>, Failure> {
        let log = File::create(self.log).map_err(|e| file_error(self.log, e))?;
        logs.push(self.log);
        for step in &self.steps {
            let input = if step.input.is_empty() {
                Stdio::null()
            } else {
                File::open(step.input).map_err(|e| file_error(step.input, e))?.into()
            };
            let output = redirect(step.output, &log)?;
            let errors = redirect(step.errors, &log)?;
            // An earlier failing step must never pick up a stale warning file.
            if !step.errors.is_empty() {
                logs.push(step.errors);
            }
            let program = step.args[0];
            let status = Command::new(program)
                .args(&step.args[1..])
                .stdin(input)
                .stdout(output)
                .stderr(errors)
                .status()
                .map_err(|e| {
                    let code = if e.kind() == io::ErrorKind::NotFound { 127 } else { 126 };
                    (code, format!("{program}: {e}"))
                })?;
            if !status.success() {
                let code = status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
                return Err((code, String::new()));
            }
        }
        self.fingerprint
            .map(|(seed, path)| seed.file(path).map_err(|e| file_error(path, e)))
            .transpose()
    }

    fn execute(&self) -> Result<Option<Hash>, Vec<u8>> {
        let mut logs = Vec::new();
        self.run(&mut logs).map_err(|(code, cause)| {
            let mut detail = format!("{} failed (exit {code}): ", self.label).into_bytes();
            for path in logs {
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

fn batch(request: &str) -> Result<ExitCode, String> {
    let mut fields = Fields(request.strip_prefix("IJ2\n").ok_or("invalid IJ2 header")?);
    let workers = u32::try_from(fields.count()?).map_err(|_| "invalid worker count")?;
    let seed = fields.seed()?;
    let jobs = fields.list(|f| f.job(seed))?;
    if !fields.0.is_empty() {
        return Err("trailing bytes after job list".into());
    }
    let limit = u32::try_from(jobs.len()).unwrap_or(u32::MAX);
    let requested = if workers == 0 { idris_rt_shard::idris_rt_shard_default_count() } else { workers };
    let workers = requested.min(limit);
    let mut pool = Pool::new(workers).ok_or("cannot start compiler job pool")?;
    let mut outcomes = vec![None; jobs.len()];
    pool.for_each_job(&mut outcomes, |index, outcome| {
        *outcome = Some(jobs[index].execute());
    });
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
        eprintln!("usage: idris-llvm-jobs <request-file>");
        return ExitCode::from(2);
    };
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
