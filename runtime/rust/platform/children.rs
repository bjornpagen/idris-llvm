// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
//! A batch owns its children, never the host's SIGCHLD disposition or unrelated
//! wait statuses. Completions select one pid. Only its owner may reap it.

use super::{Access, errno, read_some, stat};
use alloc::{ffi::CString, string::String, vec::Vec};
use core::{ffi::c_char, mem, ptr};

pub(crate) struct File(pub(crate) i32);

impl File {
    pub(crate) fn open(access: Access, path: &str) -> Result<Self, i32> {
        let path = CString::new(path).map_err(|_| libc::EINVAL)?;
        let file = unsafe { access.open(path.as_ptr()) }?;
        let this = Self(file.fd);
        // Dup actions must not overwrite a later input, even if the caller
        // entered the compiler with a standard stream closed.
        if this.0 >= 3 {
            return Ok(this);
        }
        let copy = unsafe { libc::fcntl(this.0, libc::F_DUPFD_CLOEXEC, 3) };
        if copy < 0 {
            return Err(errno());
        }
        Ok(Self(copy))
    }
    pub(crate) fn len(&self) -> Result<usize, i32> {
        usize::try_from(stat(self.0)?.st_size).map_err(|_| libc::EOVERFLOW)
    }
    pub(crate) fn fill(&self, mut out: &mut [u8]) -> Result<(), i32> {
        while !out.is_empty() {
            let n = unsafe { read_some(self.0, out.as_mut_ptr(), out.len()) }?;
            if n == 0 {
                return Err(libc::EIO);
            }
            out = &mut out[n..];
        }
        Ok(())
    }
    pub(crate) fn contents(path: &str) -> Result<String, i32> {
        let file = Self::open(Access::Read, path)?;
        file.read_all()
    }
    // Combined output can exceed pipe capacity. The child writes directly
    // into an unlinked file. Only the parent keeps a descriptor after wait.
    pub(crate) fn capture() -> Result<Self, i32> {
        unsafe {
            let stream = libc::tmpfile();
            if stream.is_null() {
                return Err(errno());
            }
            let fd = libc::fcntl(libc::fileno(stream), libc::F_DUPFD_CLOEXEC, 3);
            let result = if fd < 0 { Err(errno()) } else { Ok(Self(fd)) };
            libc::fclose(stream);
            result
        }
    }
    pub(crate) fn read_all(&self) -> Result<String, i32> {
        if unsafe { libc::lseek(self.0, 0, libc::SEEK_SET) } < 0 {
            return Err(errno());
        }
        let mut data = alloc::vec![0;self.len()?];
        self.fill(&mut data)?;
        Ok(String::from_utf8_lossy(&data).into_owned())
    }
}

impl Drop for File {
    fn drop(&mut self) {
        unsafe {
            libc::close(self.0);
        }
    }
}

#[cfg(target_vendor = "apple")]
unsafe extern "C" {
    fn _NSGetEnviron() -> *mut *mut *mut c_char;
}
#[cfg(target_os = "linux")]
unsafe extern "C" {
    static mut environ: *mut *mut c_char;
}

fn check(code: i32) -> Result<(), i32> {
    if code == 0 { Ok(()) } else { Err(code) }
}

struct Redirect(libc::posix_spawn_file_actions_t);
impl Drop for Redirect {
    fn drop(&mut self) {
        unsafe {
            libc::posix_spawn_file_actions_destroy(&mut self.0);
        }
    }
}
struct Signals(libc::posix_spawnattr_t);
impl Drop for Signals {
    fn drop(&mut self) {
        unsafe {
            libc::posix_spawnattr_destroy(&mut self.0);
        }
    }
}

fn launch(argv: &[*mut c_char], files: [i32; 3], grouped: bool) -> Result<i32, i32> {
    unsafe {
        let mut actions = mem::zeroed();
        check(libc::posix_spawn_file_actions_init(&mut actions))?;
        let mut actions = Redirect(actions);
        for (n, fd) in files.into_iter().enumerate() {
            check(libc::posix_spawn_file_actions_adddup2(
                &mut actions.0,
                fd,
                n as i32,
            ))?;
        }
        let mut attrs = mem::zeroed();
        check(libc::posix_spawnattr_init(&mut attrs))?;
        let mut attrs = Signals(attrs);
        let mut mask = mem::zeroed();
        libc::sigemptyset(&mut mask);
        check(libc::posix_spawnattr_setsigmask(&mut attrs.0, &mask))?;
        libc::sigaddset(&mut mask, libc::SIGPIPE);
        check(libc::posix_spawnattr_setsigdefault(&mut attrs.0, &mask))?;
        let mut flags = libc::POSIX_SPAWN_SETSIGMASK | libc::POSIX_SPAWN_SETSIGDEF;
        if grouped {
            check(libc::posix_spawnattr_setpgroup(&mut attrs.0, 0))?;
            flags |= libc::POSIX_SPAWN_SETPGROUP;
        }
        check(libc::posix_spawnattr_setflags(&mut attrs.0, flags as _))?;
        let mut pid = 0;
        #[cfg(target_vendor = "apple")]
        let env = *_NSGetEnviron();
        #[cfg(target_os = "linux")]
        let env = environ;
        check(libc::posix_spawnp(
            &mut pid,
            argv[0],
            &actions.0,
            &attrs.0,
            argv.as_ptr() as _,
            env as _,
        ))?;
        Ok(pid)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ReapStats {
    pub(crate) pid: i32,
    pub(crate) start_us: u64,
    pub(crate) end_us: u64,
    pub(crate) user_us: u64,
    pub(crate) sys_us: u64,
    pub(crate) max_rss_kib: u64,
    pub(crate) exit_code: i32,
}

pub(crate) struct Child {
    pid: i32,
    start_us: u64,
    grouped: bool,
    #[cfg(target_os = "linux")]
    witness: Option<File>,
    #[cfg(target_vendor = "apple")]
    done: bool,
}

impl Child {
    fn reap(&mut self) -> Result<ReapStats, i32> {
        let reaped_pid = self.pid;
        loop {
            let mut code = 0;
            let mut usage: libc::rusage = unsafe { mem::zeroed() };
            let pid = unsafe { libc::wait4(self.pid, &mut code, 0, &mut usage) };
            if pid < 0 {
                let e = errno();
                if e == libc::EINTR {
                    continue;
                }
                if e == libc::ECHILD {
                    self.pid = 0;
                }
                return Err(e);
            }
            if libc::WIFEXITED(code) || libc::WIFSIGNALED(code) {
                self.pid = 0;
                let end_us = Queue::now().unwrap_or(0) / 1000;
                let exit_code = if libc::WIFEXITED(code) {
                    libc::WEXITSTATUS(code)
                } else {
                    128 + libc::WTERMSIG(code)
                };
                let user_us = (usage.ru_utime.tv_sec as u64)
                    .saturating_mul(1_000_000)
                    .saturating_add(usage.ru_utime.tv_usec as u64);
                let sys_us = (usage.ru_stime.tv_sec as u64)
                    .saturating_mul(1_000_000)
                    .saturating_add(usage.ru_stime.tv_usec as u64);
                #[cfg(target_vendor = "apple")]
                let max_rss_kib = (usage.ru_maxrss as u64) / 1024;
                #[cfg(not(target_vendor = "apple"))]
                let max_rss_kib = usage.ru_maxrss as u64;
                return Ok(ReapStats {
                    pid: reaped_pid,
                    start_us: self.start_us,
                    end_us: end_us.max(self.start_us),
                    user_us,
                    sys_us,
                    max_rss_kib,
                    exit_code,
                });
            }
        }
    }
}

impl Drop for Child {
    fn drop(&mut self) {
        if self.pid > 0 {
            let target = if self.grouped { -self.pid } else { self.pid };
            unsafe {
                libc::kill(target, libc::SIGKILL);
            }
            let _ = self.reap();
        }
    }
}

pub(crate) struct Queue {
    deadline: Option<u64>,
    #[cfg(target_vendor = "apple")]
    queue: File,
    #[cfg(target_os = "linux")]
    watch: Vec<libc::pollfd>,
}

impl Queue {
    fn now() -> Result<u64, i32> {
        let (s, ns) = super::clock(libc::CLOCK_MONOTONIC)?;
        Ok((s as u64)
            .saturating_mul(1_000_000_000)
            .saturating_add(ns as u64))
    }

    pub(crate) fn new(timeout_ms: Option<u64>) -> Result<Self, i32> {
        // With auto-reap a pid can be reused before we register interest.
        let mut action: libc::sigaction = unsafe { mem::zeroed() };
        super::status(unsafe { libc::sigaction(libc::SIGCHLD, ptr::null(), &mut action) })?;
        if action.sa_sigaction == libc::SIG_IGN || action.sa_flags & libc::SA_NOCLDWAIT != 0 {
            return Err(libc::ECHILD);
        }
        let deadline = match timeout_ms {
            Some(ms) => Some(Self::now()?.saturating_add(ms.saturating_mul(1_000_000))),
            None => None,
        };
        #[cfg(target_vendor = "apple")]
        unsafe {
            let fd = libc::kqueue();
            if fd < 0 {
                return Err(errno());
            }
            let queue = File(fd);
            if libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) < 0 {
                return Err(errno());
            }
            Ok(Self { queue, deadline })
        }
        #[cfg(target_os = "linux")]
        {
            Ok(Self {
                watch: Vec::new(),
                deadline,
            })
        }
    }
    // Recompute after every interruption, rather than restarting the timeout.
    pub(crate) fn remaining(&self) -> Result<Option<libc::timespec>, i32> {
        let Some(end) = self.deadline else {
            return Ok(None);
        };
        let ns = end.saturating_sub(Self::now()?);
        if ns == 0 {
            return Err(libc::ETIMEDOUT);
        }
        Ok(Some(libc::timespec {
            tv_sec: (ns / 1_000_000_000) as _,
            tv_nsec: (ns % 1_000_000_000) as _,
        }))
    }

    pub(crate) fn spawn(&self, args: &[&str], files: [i32; 3]) -> Result<Child, i32> {
        let args = args
            .iter()
            .map(|&s| CString::new(s))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| libc::EINVAL)?;
        let mut argv = args
            .iter()
            .map(|s| s.as_ptr().cast_mut())
            .collect::<Vec<_>>();
        argv.push(ptr::null_mut());
        let grouped = self.deadline.is_some();
        let start_us = Self::now()? / 1000;
        let run = || launch(&argv, files, grouped);
        #[cfg(target_os = "linux")]
        let pid = unsafe { super::local::with_child_cpus(run) }?;
        #[cfg(target_vendor = "apple")]
        let pid = run()?;
        let mut child = Child {
            pid,
            start_us,
            grouped,
            #[cfg(target_vendor = "apple")]
            done: false,
            #[cfg(target_os = "linux")]
            witness: None,
        };
        #[cfg(target_vendor = "apple")]
        unsafe {
            let event = libc::kevent {
                ident: pid as _,
                filter: libc::EVFILT_PROC,
                flags: libc::EV_ADD | libc::EV_ONESHOT,
                fflags: libc::NOTE_EXIT,
                data: 0,
                udata: ptr::null_mut(),
            };
            if libc::kevent(self.queue.0, &event, 1, ptr::null_mut(), 0, ptr::null()) < 0 {
                let e = errno();
                // The child may have exited between spawn and registration.
                if e != libc::ESRCH {
                    return Err(e);
                }
                child.done = true;
            }
        }
        #[cfg(target_os = "linux")]
        unsafe {
            let fd = libc::syscall(libc::SYS_pidfd_open, pid, 0) as i32;
            if fd < 0 {
                return Err(errno());
            }
            child.witness = Some(File(fd));
        }
        Ok(child)
    }

    pub(crate) fn wait<T>(&mut self, active: &mut Vec<(Child, T)>) -> Result<(T, ReapStats), i32> {
        let i = loop {
            let remaining = self.remaining()?;
            let timeout = remaining.as_ref().map_or(ptr::null(), ptr::from_ref);
            #[cfg(target_vendor = "apple")]
            unsafe {
                if let Some(i) = active.iter().position(|(c, _)| c.done) {
                    break i;
                }
                let mut event: libc::kevent = mem::zeroed();
                let ready = libc::kevent(self.queue.0, ptr::null(), 0, &mut event, 1, timeout);
                if ready == 0 {
                    return Err(libc::ETIMEDOUT);
                }
                if ready == 1 {
                    if event.flags & libc::EV_ERROR != 0 {
                        return Err(event.data as _);
                    }
                    break active
                        .iter()
                        .position(|(c, _)| c.pid as usize == event.ident)
                        .ok_or(libc::ECHILD)?;
                }
            }
            #[cfg(target_os = "linux")]
            unsafe {
                self.watch.clear();
                for (child, _) in active.iter() {
                    self.watch.push(libc::pollfd {
                        fd: child.witness.as_ref().ok_or(libc::EBADF)?.0,
                        events: libc::POLLIN,
                        revents: 0,
                    });
                }
                let ready = libc::ppoll(
                    self.watch.as_mut_ptr(),
                    self.watch.len() as _,
                    timeout,
                    ptr::null(),
                );
                if ready == 0 {
                    return Err(libc::ETIMEDOUT);
                }
                if ready > 0 {
                    break self
                        .watch
                        .iter()
                        .position(|f| f.revents != 0)
                        .ok_or(libc::ECHILD)?;
                }
            }
            let e = errno();
            if e != libc::EINTR {
                return Err(e);
            }
        };
        let (mut child, item) = active.swap_remove(i);
        Ok((item, child.reap()?))
    }
}
