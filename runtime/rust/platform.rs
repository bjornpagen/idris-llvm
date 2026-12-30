// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Native host boundary. Capture errno at the call that set it. Heap
//! reservations are inaccessible until the runtime commits whole pages.

use core::{
    ffi::{CStr, c_char, c_void},
    mem::{self, MaybeUninit},
    ptr,
    sync::atomic::{AtomicPtr, Ordering},
};

mod cgroup_paths;
pub(crate) mod children;
pub(crate) mod local;
use cgroup_paths::{Group, Path, find_group};

pub(crate) const PAGE: usize = {
    let bytes = crate::setting(env!("IDRIS_RT_PAGE_SIZE"));
    assert!(bytes >= 4 && bytes.is_power_of_two());
    bytes
};

#[inline(always)]
pub(crate) fn errno_slot() -> *mut i32 {
    #[cfg(target_vendor = "apple")]
    unsafe { libc::__error() }
    #[cfg(target_os = "linux")]
    unsafe { libc::__errno_location() }
}

#[inline(always)]
pub(crate) fn errno() -> i32 { unsafe { *errno_slot() } }

pub(crate) fn status(code: i32) -> Result<(), i32> {
    if code == 0 { Ok(()) } else { Err(errno()) }
}

#[inline(always)]
pub(crate) fn cpu_features() -> u64 {
    unsafe extern "C" { fn idris_rt_cpu_features() -> u64; }
    unsafe { idris_rt_cpu_features() }
}

#[inline(always)]
pub(crate) fn system_page_size() -> usize {
    unsafe { libc::sysconf(libc::_SC_PAGESIZE) as usize }
}

pub(crate) fn address_space_limit() -> usize {
    unsafe {
        let mut limit: libc::rlimit = mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_AS, &mut limit) != 0 || limit.rlim_cur == libc::RLIM_INFINITY {
            usize::MAX
        } else {
            limit.rlim_cur as usize
        }
    }
}

pub(crate) fn commit_limit() -> usize {
    #[cfg(target_vendor = "apple")]
    { usize::MAX }
    #[cfg(target_os = "linux")]
    unsafe { cgroup_limit(c"".as_ptr()) }
}

const ANON: i32 = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS;

#[cfg(target_vendor = "apple")]
fn reserve(size: usize) -> *mut u8 {
    let p = unsafe { libc::mmap(ptr::null_mut(), size, libc::PROT_NONE, ANON, -1, 0) };
    if p == libc::MAP_FAILED { ptr::null_mut() } else { p.cast() }
}

pub(crate) unsafe fn commit(p: *mut u8, size: usize) -> bool {
    unsafe { libc::mprotect(p.cast(), size, libc::PROT_READ | libc::PROT_WRITE) == 0 }
}

pub(crate) unsafe fn release(p: *mut u8, size: usize) {
    unsafe { libc::munmap(p.cast(), size); }
}

pub(crate) enum Placed { Reserved, Occupied, Refused }

pub(crate) fn reserve_at(base: usize, size: usize) -> Placed {
    #[cfg(target_vendor = "apple")]
    let flags = ANON;
    #[cfg(target_os = "linux")]
    let flags = ANON | libc::MAP_FIXED_NOREPLACE;
    let p = unsafe { libc::mmap(base as *mut _, size, libc::PROT_NONE, flags, -1, 0) };
    if p == libc::MAP_FAILED {
        #[cfg(target_os = "linux")]
        if errno() == libc::EEXIST { return Placed::Occupied; }
        return Placed::Refused;
    }
    if p as usize == base { return Placed::Reserved; }
    unsafe { release(p.cast(), size); }
    Placed::Occupied
}

#[cfg(target_os = "ios")]
pub(crate) fn heap_span(alignment: usize) -> (usize, usize) {
    let limit = address_space_limit().min(isize::MAX as usize);
    let mut bytes = limit - limit % PAGE;
    while bytes > alignment {
        let p = reserve(bytes);
        if !p.is_null() {
            unsafe { release(p, bytes) };
            let base = p.addr().next_multiple_of(alignment);
            return (base, bytes - (base - p.addr()));
        }
        bytes = (bytes / 2) & !(PAGE - 1);
    }
    (0, 0)
}

#[cfg(not(target_os = "ios"))]
pub(crate) fn heap_span(alignment: usize) -> (usize, usize) {
    #[cfg(target_os = "macos")]
    let (start, top) = {
        let p = reserve(2 * alignment);
        if p.is_null() { return (0, 0); }
        unsafe { release(p, 2 * alignment); }
        (p as usize, 0x0000_7fff_fe00_0000usize)
    };
    #[cfg(target_os = "linux")]
    let (start, top) = {
        let local = 0u8;
        let stack = &raw const local as usize;
        (unsafe { libc::sbrk(0) as usize }, 1usize.wrapping_shl(usize::BITS - stack.leading_zeros()))
    };
    let base = (start + alignment - 1) & !(alignment - 1);
    (base, top.saturating_sub(base))
}

// --- Files & Descriptors ---

#[derive(Clone, Copy)]
pub(crate) enum Access { Read, Truncate, Append, Update, Replace, Extend }

impl Access {
    pub(crate) fn reads(self) -> bool { !matches!(self, Self::Truncate | Self::Append) }
    pub(crate) fn writes(self) -> bool { !matches!(self, Self::Read) }

    pub(crate) unsafe fn open(self, path: *const c_char) -> Result<OpenFile, i32> {
        let flags = match self {
            Self::Read => libc::O_RDONLY,
            Self::Truncate => libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
            Self::Append => libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND,
            Self::Update => libc::O_RDWR,
            Self::Replace => libc::O_RDWR | libc::O_CREAT | libc::O_TRUNC,
            Self::Extend => libc::O_RDWR | libc::O_CREAT | libc::O_APPEND,
        };
        let fd = unsafe { libc::open(path, flags | libc::O_CLOEXEC, 0o666i32) };
        if fd < 0 { Err(errno()) } else { Ok(OpenFile { fd, access: self, pipe: None }) }
    }
}

pub(crate) struct OpenFile {
    pub(crate) fd: i32,
    pub(crate) access: Access,
    pipe: Option<ptr::NonNull<libc::FILE>>,
}

impl OpenFile {
    pub(crate) const STDIN: Self = Self { fd: libc::STDIN_FILENO, access: Access::Read, pipe: None };

    pub(crate) unsafe fn pipe(command: *const c_char, mode: &[u8]) -> Result<Self, i32> {
        let (access, mode) = match mode {
            b"r" => (Access::Read, c"r"),
            b"w" => (Access::Truncate, c"w"),
            _ => return Err(libc::EINVAL),
        };
        let launch = || ptr::NonNull::new(unsafe { libc::popen(command, mode.as_ptr()) }).ok_or_else(errno);
        #[cfg(target_os = "linux")]
        let pipe = unsafe { local::with_child_cpus(launch) }?;
        #[cfg(not(target_os = "linux"))]
        let pipe = launch()?;
        let fd = unsafe { libc::fileno(pipe.as_ptr()) };
        if fd < 0 {
            let error = errno();
            unsafe { libc::pclose(pipe.as_ptr()) };
            return Err(error);
        }
        Ok(Self { fd, access, pipe: Some(pipe) })
    }

    pub(crate) fn is_pipe(&self) -> bool { self.pipe.is_some() }

    pub(crate) fn close(self) -> Result<i32, i32> {
        let Some(pipe) = self.pipe else {
            return status(unsafe { libc::close(self.fd) }).map(|()| 0);
        };
        let code = unsafe { libc::pclose(pipe.as_ptr()) };
        if code < 0 { Err(errno()) }
        else if libc::WIFEXITED(code) { Ok(libc::WEXITSTATUS(code)) }
        else { Ok(-1) }
    }
}

pub(crate) fn stat(fd: i32) -> Result<libc::stat, i32> {
    unsafe {
        let mut file: libc::stat = mem::zeroed();
        status(libc::fstat(fd, &mut file))?;
        Ok(file)
    }
}

pub(crate) fn poll(fd: i32) -> Result<i64, i32> {
    if fd as usize >= libc::FD_SETSIZE { return Err(libc::EINVAL); }
    unsafe {
        let mut set: libc::fd_set = mem::zeroed();
        libc::FD_SET(fd, &mut set);
        let mut wait = libc::timeval { tv_sec: 1, tv_usec: 0 };
        let n = libc::select(fd + 1, &mut set, ptr::null_mut(), ptr::null_mut(), &mut wait);
        if n < 0 { Err(errno()) } else { Ok(n as i64) }
    }
}

#[inline(always)]
pub(crate) unsafe fn write_all(fd: i32, mut p: *const u8, mut n: usize) -> Result<(), i32> {
    while n > 0 {
        let step = unsafe { libc::write(fd, p.cast(), n) };
        if step < 0 {
            let e = errno();
            if e == libc::EINTR { continue; }
            return Err(e);
        }
        p = unsafe { p.add(step as usize) };
        n -= step as usize;
    }
    Ok(())
}

pub(crate) unsafe fn read_some(fd: i32, p: *mut u8, n: usize) -> Result<usize, i32> {
    loop {
        let got = unsafe { libc::read(fd, p.cast(), n) };
        if got >= 0 { return Ok(got as usize); }
        let e = errno();
        if e != libc::EINTR { return Err(e); }
    }
}

pub(crate) unsafe fn next_entry(dir: *mut libc::DIR) -> Result<*const c_char, i32> {
    unsafe {
        *errno_slot() = 0;
        let item = libc::readdir(dir);
        if item.is_null() { Err(errno()) } else { Ok((&raw const (*item).d_name).cast()) }
    }
}

// --- Process, Terminal & Clocks ---

pub(crate) fn raise_signal(signal: i32) -> ! {
    unsafe {
        if signal == libc::SIGPIPE {
            libc::signal(libc::SIGPIPE, libc::SIG_DFL);
            let mut pipe = mem::zeroed();
            libc::sigemptyset(&mut pipe);
            libc::sigaddset(&mut pipe, libc::SIGPIPE);
            libc::sigprocmask(libc::SIG_UNBLOCK, &pipe, ptr::null_mut());
            libc::raise(libc::SIGPIPE);
        }
        libc::signal(libc::SIGABRT, libc::SIG_DFL);
        libc::abort();
    }
}

pub(crate) unsafe fn environment_entry(index: i64) -> *const c_char {
    unsafe extern "C" { static mut environ: *mut *mut c_char; }
    unsafe {
        let mut at = environ;
        if at.is_null() || index < 0 { return ptr::null(); }
        for _ in 0..index {
            if (*at).is_null() { return ptr::null(); }
            at = at.add(1);
        }
        *at
    }
}

pub(crate) fn clock(id: libc::clockid_t) -> Result<(i64, i64), i32> {
    unsafe {
        let mut reading: libc::timespec = mem::zeroed();
        status(libc::clock_gettime(id, &mut reading))?;
        Ok((reading.tv_sec, reading.tv_nsec))
    }
}

static mut INITIAL_TERM: Option<libc::termios> = None;

pub(crate) unsafe fn raw_mode() -> Result<(), i32> {
    unsafe {
        let mut mode: libc::termios = mem::zeroed();
        status(libc::tcgetattr(libc::STDIN_FILENO, &mut mode))?;
        let slot = core::ptr::addr_of_mut!(INITIAL_TERM);
        if (*slot).is_none() { *slot = Some(mode); }
        mode.c_lflag &= !(libc::ECHO | libc::ICANON);
        status(libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &mode))
    }
}

pub(crate) unsafe fn restore_mode() {
    unsafe {
        if let Some(mode) = *core::ptr::addr_of!(INITIAL_TERM) {
            libc::tcsetattr(libc::STDIN_FILENO, libc::TCSAFLUSH, &mode);
        }
    }
}

pub(crate) fn terminal_size() -> (i64, i64) {
    unsafe {
        let mut size: libc::winsize = mem::zeroed();
        if libc::ioctl(libc::STDIN_FILENO, libc::TIOCGWINSZ, &mut size) != 0
            && libc::ioctl(libc::STDOUT_FILENO, libc::TIOCGWINSZ, &mut size) != 0
        {
            return (0, 0);
        }
        (size.ws_col as i64, size.ws_row as i64)
    }
}

// --- Stacks & Faults ---

pub(crate) fn thread_stack_minimum() -> usize {
    unsafe { libc::sysconf(libc::_SC_THREAD_STACK_MIN).max(0) as usize }
}

pub(crate) fn signal_stack_minimum() -> usize {
    #[cfg(target_os = "linux")]
    {
        let min = unsafe { libc::getauxval(51) as usize };
        if min != 0 { return min; }
    }
    libc::MINSIGSTKSZ
}

pub(crate) unsafe fn run_thread(
    run: extern "C" fn(*mut c_void) -> *mut c_void, arg: *mut c_void, stack: *mut u8, size: usize,
) -> bool {
    unsafe extern "C" {
        fn pthread_attr_setstack(attr: *mut libc::pthread_attr_t, base: *mut c_void, n: usize) -> i32;
    }
    unsafe {
        let mut attr = MaybeUninit::uninit();
        if libc::pthread_attr_init(attr.as_mut_ptr()) != 0 { return false; }
        let mut id = MaybeUninit::uninit();
        let started = pthread_attr_setstack(attr.as_mut_ptr(), stack.cast(), size) == 0
            && libc::pthread_create(id.as_mut_ptr(), attr.as_ptr(), run, arg) == 0;
        libc::pthread_attr_destroy(attr.as_mut_ptr());
        if !started { return false; }
        let (mut all, mut before) = (mem::zeroed(), mem::zeroed());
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

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_on_signal(signal: i32, info: *mut libc::siginfo_t, _: *mut c_void) {
    unsafe {
        let handler: fn(usize) = mem::transmute(HANDLER.load(Ordering::Acquire));
        handler((*info).si_addr() as usize);
        let old = if signal == libc::SIGBUS { &raw const BUS } else { &raw const SEGV };
        libc::sigaction(signal, old.cast(), ptr::null_mut());
    }
}

pub(crate) unsafe fn catch_faults(handler: fn(usize)) {
    if !HANDLER.swap(handler as *mut (), Ordering::AcqRel).is_null() { return; }
    unsafe {
        let mut action: libc::sigaction = mem::zeroed();
        action.sa_sigaction = idris_rt_on_signal as *const () as libc::sighandler_t;
        action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaction(libc::SIGSEGV, &action, (&raw mut SEGV).cast());
        libc::sigaction(libc::SIGBUS, &action, (&raw mut BUS).cast());
    }
}

// --- Cgroups ---

fn parse_limit(mut value: &[u8]) -> Option<usize> {
    while let [rest @ .., b' ' | b'\n'] = value { value = rest; }
    if value == b"max" { return Some(usize::MAX); }
    if value.is_empty() { return None; }
    let mut n = 0usize;
    for &digit in value {
        if !digit.is_ascii_digit() { return None; }
        n = n.saturating_mul(10).saturating_add((digit - b'0') as usize);
    }
    Some(n)
}

fn cgroup_bytes(path: &Path, name: &[u8]) -> Option<usize> {
    parse_limit(path.read_item(name, &mut [0; 22])?)
}

fn field<'a>(text: &'a [u8], name: &[u8]) -> Option<&'a [u8]> {
    text.split(|&b| b == b'\n').find_map(|line| line.strip_prefix(name))
}

fn system_swap(root: &[u8]) -> Option<usize> {
    let mut buffer = [0; PAGE];
    let text = Path::join(root, b"/proc/meminfo")?.open()?.small(&mut buffer)?;
    let mut value = field(text, b"SwapTotal:")?.strip_suffix(b" kB")?;
    while let [b' ', rest @ ..] = value { value = rest; }
    Some(parse_limit(value)?.saturating_mul(1024))
}

fn cgroup_v2(root: &[u8], leaf: Path) -> usize {
    let (mut at, mut limit, mut swap) = (leaf, usize::MAX, None);
    loop {
        limit = limit.min(cgroup_bytes(&at, b"/memory.max").unwrap_or(usize::MAX));
        if let Some(n) = cgroup_bytes(&at, b"/memory.swap.max") {
            swap = Some(n.min(swap.unwrap_or(usize::MAX)));
        }
        if !at.parent() { break; }
    }
    if limit == usize::MAX { return usize::MAX; }
    let swap = swap.map_or(0, |n| n.min(system_swap(root).unwrap_or(0)));
    let current = cgroup_bytes(&leaf, b"/memory.current").unwrap_or(0);
    let swapped = if swap == 0 { 0 } else { cgroup_bytes(&leaf, b"/memory.swap.current").unwrap_or(0) };
    limit.saturating_add(swap).saturating_sub(current.saturating_add(swapped))
}

fn cgroup_v1(leaf: Path) -> Option<usize> {
    let mut at = leaf;
    at.push(b"/memory.stat")?;
    let mut buffer = [0; PAGE];
    let text = at.open()?.small(&mut buffer)?;
    let finite = |key: &[u8]| parse_limit(field(text, key)?).filter(|&bytes| bytes < 1usize << 62);
    let (limit, used) = if let Some(n) = finite(b"hierarchical_memsw_limit ") {
        (n, cgroup_bytes(&leaf, b"/memory.memsw.usage_in_bytes"))
    } else {
        (finite(b"hierarchical_memory_limit ")?, cgroup_bytes(&leaf, b"/memory.usage_in_bytes"))
    };
    Some(limit.saturating_sub(used.unwrap_or(0)))
}

pub(crate) unsafe fn cgroup_limit(root: *const c_char) -> usize {
    let root = unsafe { CStr::from_ptr(root) }.to_bytes();
    match find_group(root, b"memory") {
        None => usize::MAX,
        Some(Group::V1(leaf)) => cgroup_v1(leaf).unwrap_or(usize::MAX),
        Some(Group::V2(leaf)) => cgroup_v2(root, leaf),
    }
}
