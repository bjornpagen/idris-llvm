// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use super::{
    BUFFER_SIZE, Gathered, NONE, Slot, Str, decoded, fail, handles, keep, memory, new_slot, output,
    platform::{self, Access},
    saved, slot, status,
    streams::{Channel, Ending, Stream},
    strings,
};
use crate::memory::buffer::bytes;
use core::slice;

unsafe fn owned(p: *const u8, n: usize) -> i64 {
    unsafe { new_slot(Slot::Owned(strings::decode_utf8(p, n))) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_current() -> i64 {
    let mut path = Gathered::new();
    let mut size = libc::PATH_MAX as usize;
    loop {
        let p = path.room(size).cast();
        match unsafe { platform::current_directory(p, size) } {
            Ok(()) => return unsafe { new_slot(Slot::Owned(decoded(p))) },
            Err(libc::ERANGE) => size = size.saturating_mul(2),
            Err(e) => {
                fail(e);
                return NONE;
            }
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_change(path: *const Str) -> i64 {
    unsafe { status(platform::change_directory(Gathered::c_text(path).c())) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_create(path: *const Str) -> i64 {
    unsafe { status(platform::create_directory(Gathered::c_text(path).c())) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_remove(path: *const Str) {
    unsafe {
        status(platform::remove_directory(Gathered::c_text(path).c()));
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_open(path: *const Str) -> i64 {
    unsafe {
        let Some(dir) = saved(platform::open_directory(Gathered::c_text(path).c())) else {
            return NONE;
        };
        handles::new_directory(dir)
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_close(handle: i64) {
    unsafe {
        match slot(handle) {
            item @ Slot::Directory(_, _) => {
                handles::close(handle, item);
            }
            _ => fail(libc::EBADF),
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_dir_entry(handle: i64) -> i64 {
    unsafe {
        let Slot::Directory(dir, entry) = slot(handle) else {
            fail(libc::EBADF);
            return NONE;
        };
        let Some(name) = saved(platform::next_entry(dir)) else {
            return NONE;
        };
        // Unlike any other operation, readdir clears the saved code
        // on success as well as at the end of a directory.
        fail(0);
        keep(entry, decoded(name));
        entry
    }
}

fn access(mode: &[u8]) -> Option<Access> {
    let (&kind, rest) = mode.split_first()?;
    let mut plus = false;
    for &c in rest {
        match c {
            b'+' if !plus => plus = true,
            b'b' => {}
            _ => return None,
        }
    }
    Some(match (kind, plus) {
        (b'r', false) => Access::Read,
        (b'w', false) => Access::Truncate,
        (b'a', false) => Access::Append,
        (b'r', true) => Access::Update,
        (b'w', true) => Access::Replace,
        (b'a', true) => Access::Extend,
        _ => return None,
    })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_open(path: *const Str, mode: *const Str) -> i64 {
    unsafe {
        let Some(access) = access(slice::from_raw_parts(Str::data(mode), (*mode).bytes)) else {
            fail(libc::EINVAL);
            return NONE;
        };
        let Some(file) = saved(access.open(Gathered::c_text(path).c())) else {
            return NONE;
        };
        new_slot(Slot::File(Channel::open(file)))
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_close(handle: i64) {
    unsafe {
        match slot(handle) {
            item @ Slot::File(_) => {
                handles::close(handle, item);
            }
            Slot::Output => output::flush(),
            Slot::Input | Slot::Error => {}
            _ => fail(libc::EBADF),
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_pipe_open(command: *const Str, mode: *const Str) -> i64 {
    unsafe {
        let mode = slice::from_raw_parts(Str::data(mode), (*mode).bytes);
        output::flush();
        let Some(file) = saved(platform::OpenFile::pipe(
            Gathered::c_text(command).c(),
            mode,
        )) else {
            return NONE;
        };
        new_slot(Slot::File(Channel::open(file)))
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_pipe_close(handle: i64) -> i64 {
    unsafe {
        match slot(handle) {
            item @ Slot::File(channel) if (*channel).is_pipe() => handles::close(handle, item),
            _ => {
                fail(libc::EBADF);
                NONE
            }
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_error(handle: i64) -> i64 {
    unsafe { Stream::of(handle).failed() as i64 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_eof(handle: i64) -> i64 {
    unsafe { Stream::of(handle).ended() as i64 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_flush(handle: i64) -> i64 {
    unsafe { Stream::of(handle).flush() as i64 - 1 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_remove(path: *const Str) -> i64 {
    unsafe { status(platform::remove(Gathered::c_text(path).c())) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_chmod(path: *const Str, mode: i64) -> i64 {
    unsafe { status(platform::chmod(Gathered::c_text(path).c(), mode)) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_size(handle: i64) -> i64 {
    unsafe { saved(platform::stat(Stream::of(handle).fd())).map_or(-1, |file| file.st_size) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_poll(handle: i64) -> i64 {
    unsafe { Stream::of(handle).poll() }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_is_tty(handle: i64) -> i64 {
    unsafe { platform::is_terminal(Stream::of(handle).fd()) as i64 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_time(handle: i64) -> i64 {
    unsafe {
        // All six fields come from one observation. A failed observation
        // still returns an owned handle, with all fields set to -1.
        let times = saved(platform::stat(Stream::of(handle).fd())).map_or([-1; 6], |s| {
            [
                s.st_atime,
                s.st_atime_nsec,
                s.st_mtime,
                s.st_mtime_nsec,
                s.st_ctime,
                s.st_ctime_nsec,
            ]
        });
        let p = memory::allocate(size_of::<[i64; 6]>()).cast::<[i64; 6]>();
        p.write(times);
        new_slot(Slot::Times(p))
    }
}

macro_rules! file_time {
    ($name:ident,$index:literal) => {
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $name(handle: i64) -> i64 {
            unsafe {
                match slot(handle) {
                    Slot::Times(p) => (*p)[$index],
                    _ => -1,
                }
            }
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
unsafe extern "C" fn idris_rt_io_get_byte() -> i32 {
    unsafe { Stream::of(0).byte().unwrap_or(255) as i32 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_get_line() -> *const Str {
    unsafe {
        Stream::of(0).line(false, |p, mut n, ending| {
            if let Ending::Line = ending {
                n -= 1;
                if n > 0 && *p.add(n - 1) == b'\r' {
                    n -= 1;
                }
            }
            strings::decode_utf8(p, n)
        })
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_read_line(handle: i64) -> i64 {
    unsafe {
        Stream::of(handle).line(false, |p, n, ending| {
            if n == 0 && matches!(ending, Ending::Failed) {
                NONE
            } else {
                owned(p, n)
            }
        })
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_read_chars(max: i64, handle: i64) -> i64 {
    if max <= 0 {
        return NONE;
    }
    let wanted = max as usize;
    unsafe {
        let stream = Stream::of(handle);
        let Ok((p, n @ 1..)) = stream.held() else {
            return NONE;
        };
        if n >= wanted {
            let result = owned(p, wanted);
            stream.consume(wanted);
            return result;
        }
        let mut chars = Gathered::new();
        while chars.len < wanted {
            let step = (wanted - chars.len).min(BUFFER_SIZE);
            let got = stream.read(chars.room(step), step);
            chars.len += got;
            if got < step {
                break;
            }
        }
        owned(chars.data, chars.len)
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_read_char(handle: i64) -> i64 {
    unsafe { Stream::of(handle).byte().map_or(-1, i64::from) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_seek_line(handle: i64) -> i64 {
    unsafe {
        Stream::of(handle).line(true, |_, _, ending| {
            if matches!(ending, Ending::Failed) {
                -1
            } else {
                0
            }
        })
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_file_write_line(handle: i64, line: *const Str) -> i64 {
    unsafe { Stream::of(handle).write(Str::data(line), (*line).bytes) as i64 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_write_bytes(
    handle: i64,
    cell: *mut u8,
    offset: i64,
    n: i64,
) -> i64 {
    unsafe {
        if Stream::of(handle).write(bytes(cell, offset), n as usize) {
            n
        } else {
            0
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn idris_rt_io_read_bytes(
    handle: i64,
    cell: *mut u8,
    offset: i64,
    n: i64,
) -> i64 {
    unsafe { Stream::of(handle).read(bytes(cell, offset), n as usize) as i64 }
}
