// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{
    BUFFER_SIZE, NONE, Slot, Str, c_text, decoded, fail, handles, keep, memory, new_slot,
    platform::{self, Access},
    saved, slot, status,
    streams::{self, Channel, Ending, Stream},
    strings,
};
use crate::memory::buffer::checked_range;
use alloc::vec::Vec;
use core::{ffi::c_char, ptr};

unsafe fn owned(bytes: &[u8]) -> i64 {
    unsafe { new_slot(Slot::Owned(strings::decode_utf8(bytes.as_ptr(), bytes.len()))) }
}

unsafe fn path_status(path: *const Str, f: impl FnOnce(*const c_char) -> i32) -> i64 {
    status(platform::status(f(unsafe { c_text(path) }.as_ptr().cast())))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_current() -> i64 {
    let (mut path, mut size) = (Vec::new(), libc::PATH_MAX as usize);
    loop {
        path.resize(size, 0);
        if !unsafe { libc::getcwd(path.as_mut_ptr().cast(), size) }.is_null() {
            return unsafe { new_slot(Slot::Owned(decoded(path.as_ptr().cast()))) };
        }
        match platform::errno() { libc::ERANGE => size = size.saturating_mul(2), e => { fail(e); return NONE; } }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_change(path: *const Str) -> i64 { unsafe { path_status(path, |p| libc::chdir(p)) } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_create(path: *const Str) -> i64 { unsafe { path_status(path, |p| libc::mkdir(p, 0o777)) } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_remove(path: *const Str) { unsafe { path_status(path, |p| libc::rmdir(p)); } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_open(path: *const Str) -> i64 {
    let d = unsafe { libc::opendir(c_text(path).as_ptr().cast()) };
    if d.is_null() { fail(platform::errno()); NONE }
    else { unsafe { let entry = new_slot(Slot::Kept(ptr::null())); new_slot(Slot::Directory(d, entry)) } }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_close(handle: i64) {
    match unsafe { slot(handle) } {
        item @ Slot::Directory(_, _) => { unsafe { handles::close(handle, item); } }
        _ => fail(libc::EBADF),
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_entry(handle: i64) -> i64 {
    unsafe {
        let Slot::Directory(dir, entry) = slot(handle) else { fail(libc::EBADF); return NONE; };
        let Some(name) = saved(platform::next_entry(dir)) else { return NONE };
        fail(0);
        keep(entry, decoded(name));
        entry
    }
}

fn access(mode: &[u8]) -> Option<Access> {
    let (&kind, rest) = mode.split_first()?;
    if !rest.iter().all(|&c| c == b'b' || c == b'+') || rest.iter().filter(|&&c| c == b'+').count() > 1 { return None; }
    let plus = rest.contains(&b'+');
    Some(match kind {
        b'r' => if plus { Access::Update } else { Access::Read },
        b'w' => if plus { Access::Replace } else { Access::Truncate },
        b'a' => if plus { Access::Extend } else { Access::Append },
        _ => return None,
    })
}

unsafe fn open_file(result: Result<platform::OpenFile, i32>) -> i64 {
    saved(result).map_or(NONE, |file| unsafe { new_slot(Slot::File(Channel::open(file))) })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_open(path: *const Str, mode: *const Str) -> i64 {
    let Some(access) = access(unsafe { Str::as_bytes(mode) }) else { fail(libc::EINVAL); return NONE; };
    unsafe { open_file(access.open(c_text(path).as_ptr().cast())) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_close(handle: i64) {
    unsafe {
        match slot(handle) {
            item @ Slot::File(_) => { handles::close(handle, item); }
            Slot::Output => streams::flush_output(),
            Slot::Input | Slot::Error => {}
            _ => fail(libc::EBADF),
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_pipe_open(command: *const Str, mode: *const Str) -> i64 {
    unsafe {
        streams::flush_output();
        open_file(platform::OpenFile::pipe(c_text(command).as_ptr().cast(), Str::as_bytes(mode)))
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_pipe_close(handle: i64) -> i64 {
    unsafe {
        match slot(handle) {
            item @ Slot::File(channel) if (*channel).file.is_pipe() => handles::close(handle, item),
            _ => { fail(libc::EBADF); NONE }
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_error(handle: i64) -> i64 { unsafe { Stream::of(handle).failed() as i64 } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_eof(handle: i64) -> i64 { unsafe { Stream::of(handle).ended() as i64 } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_flush(handle: i64) -> i64 { unsafe { Stream::of(handle).flush() as i64 - 1 } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_remove(path: *const Str) -> i64 { unsafe { path_status(path, |p| libc::remove(p)) } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_rename(from: *const Str, to: *const Str) -> i64 {
    unsafe { path_status(from, |from| libc::rename(from, c_text(to).as_ptr().cast())) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_chmod(path: *const Str, mode: i64) -> i64 {
    unsafe { path_status(path, |p| libc::chmod(p, mode as libc::mode_t)) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_size(handle: i64) -> i64 {
    unsafe { saved(platform::stat(Stream::of(handle).fd())).map_or(-1, |file| file.st_size) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_poll(handle: i64) -> i64 { unsafe { Stream::of(handle).poll() } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_is_tty(handle: i64) -> i64 { unsafe { (libc::isatty(Stream::of(handle).fd()) == 1) as i64 } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_time(handle: i64) -> i64 {
    unsafe {
        let times = saved(platform::stat(Stream::of(handle).fd())).map_or([-1; 6], |s| {
            [s.st_atime, s.st_atime_nsec, s.st_mtime, s.st_mtime_nsec, s.st_ctime, s.st_ctime_nsec]
        });
        let p = memory::allocate(size_of::<[i64; 6]>()).cast::<[i64; 6]>();
        p.write(times);
        new_slot(Slot::Times(p))
    }
}

macro_rules! file_time {
    ($name:ident, $index:literal) => {
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $name(handle: i64) -> i64 {
            unsafe { match slot(handle) { Slot::Times(p) => (*p)[$index], _ => -1 } }
        }
    };
}
file_time!(idris_rt_handle_file_time_atime_sec, 0);
file_time!(idris_rt_handle_file_time_atime_nsec, 1);
file_time!(idris_rt_handle_file_time_mtime_sec, 2);
file_time!(idris_rt_handle_file_time_mtime_nsec, 3);
file_time!(idris_rt_handle_file_time_ctime_sec, 4);
file_time!(idris_rt_handle_file_time_ctime_nsec, 5);

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_get_byte() -> i32 { unsafe { Stream::of(0).byte().unwrap_or(255) as i32 } }
#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_get_char() -> i32 { unsafe { idris_rt_io_get_byte() } }

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_get_line() -> *const Str {
    unsafe {
        Stream::of(0).line(false, |mut b, ending| {
            if let Ending::Line = ending {
                b = b.strip_suffix(b"\n").unwrap_or(b);
                b = b.strip_suffix(b"\r").unwrap_or(b);
            }
            strings::decode_utf8(b.as_ptr(), b.len())
        })
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_read_line(handle: i64) -> i64 {
    unsafe {
        Stream::of(handle).line(false, |b, ending| if b.is_empty() && matches!(ending, Ending::Failed) { NONE } else { owned(b) })
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_read_chars(max: i64, handle: i64) -> i64 {
    if max <= 0 { return NONE; }
    let wanted = max as usize;
    unsafe {
        let stream = Stream::of(handle);
        if !matches!(stream.held(), Ok((_, _, 1..))) { return NONE; }
        let mut chars = Vec::new();
        while chars.len() < wanted {
            let (at, step) = (chars.len(), (wanted - chars.len()).min(BUFFER_SIZE));
            chars.resize(at + step, 0);
            let got = stream.read(chars.as_mut_ptr().add(at), step);
            chars.truncate(at + got);
            if got < step { break; }
        }
        owned(&chars)
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_read_char(handle: i64) -> i64 {
    unsafe { Stream::of(handle).byte().map_or(-1, i64::from) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_seek_line(handle: i64) -> i64 {
    unsafe { Stream::of(handle).line(true, |_, ending| if matches!(ending, Ending::Failed) { -1 } else { 0 }) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_write_line(handle: i64, line: *const Str) -> i64 {
    unsafe { Stream::of(handle).write(Str::data(line), (*line).bytes) as i64 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_write_bytes(handle: i64, cell: *mut u8, offset: i64, n: i64) -> i64 {
    let (p, len) = unsafe { checked_range(cell, offset, n) };
    unsafe { if Stream::of(handle).write(p, len) { n } else { 0 } }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_read_bytes(handle: i64, cell: *mut u8, offset: i64, n: i64) -> i64 {
    let (p, len) = unsafe { checked_range(cell, offset, n) };
    unsafe { Stream::of(handle).read(p, len) as i64 }
}
