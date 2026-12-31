// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Single authoritative catalog of sealed `idris_rt_*` runtime symbols emitted
//! into `idris_rt.r2i` alongside `idris_rt.thin.o` (both native and `wasm64-unknown-unknown`).

use crate::ir::{
    AbiScalar, Effects, FrameObservation, MemEffect, NativeDescriptor, NativeOperand, NativeResult,
    NativeScalar, OwnershipMode, sha256_bytes,
};
use crate::native::{Entry, PackageKind, R2iPackage, encode_imports};
use crate::refusal::{Refusal, RefusalReason};
use std::collections::{BTreeMap, BTreeSet};

/// One sealed `idris_rt_*` runtime entry in `idris_rt.r2i`.
#[derive(Debug, Clone, Copy)]
pub struct RuntimeEntry {
    pub entry: Entry,
    pub idris_name: &'static str,
    pub symbol: &'static str,
    pub operands: &'static [NativeOperand],
    pub result: NativeResult,
    pub effects: Effects,
    pub mem_effect: MemEffect,
    pub allocates: bool,
    pub wasm64_ok: bool,
}

const BORROW: OwnershipMode = OwnershipMode::Borrow;

const OP_I64: NativeOperand = NativeOperand::Copy(NativeScalar::Plain(AbiScalar::I64));
const OP_U64: NativeOperand = NativeOperand::Copy(NativeScalar::Plain(AbiScalar::U64));
const OP_U8: NativeOperand = NativeOperand::Copy(NativeScalar::Plain(AbiScalar::U8));
const OP_F64: NativeOperand = NativeOperand::Copy(NativeScalar::Plain(AbiScalar::F64));
const OP_CHAR: NativeOperand = NativeOperand::Copy(NativeScalar::Char);
const OP_STR_B: NativeOperand = NativeOperand::Str(BORROW);
const OP_BUF_B: NativeOperand = NativeOperand::Buffer(BORROW);
const OP_BIG_B: NativeOperand = NativeOperand::Big(BORROW);
const OP_HANDLE_B: NativeOperand = NativeOperand::PtrHandle(BORROW);

const RES_UNIT: NativeResult = NativeResult::Unit;
const RES_BOOL: NativeResult = NativeResult::Scalar(NativeScalar::Bool);
const RES_I32: NativeResult = NativeResult::Scalar(NativeScalar::Plain(AbiScalar::I32));
const RES_I64: NativeResult = NativeResult::Scalar(NativeScalar::Plain(AbiScalar::I64));
const RES_U64: NativeResult = NativeResult::Scalar(NativeScalar::Plain(AbiScalar::U64));
const RES_F64: NativeResult = NativeResult::Scalar(NativeScalar::Plain(AbiScalar::F64));
const RES_CHAR: NativeResult = NativeResult::Scalar(NativeScalar::Char);
const RES_STR: NativeResult = NativeResult::Str;
const RES_BIG: NativeResult = NativeResult::Big;
const RES_HANDLE: NativeResult = NativeResult::PtrHandle;

const PURE: Effects = Effects::PURE;
const IO: Effects = Effects::IO;
const CRASH: Effects = Effects::CRASH;
const EXIT: Effects = Effects::EXIT;
const IO_WAIT: Effects = Effects::IO_WAIT;

const M_NONE: MemEffect = MemEffect::None;
const M_READ: MemEffect = MemEffect::Read;
const M_ARG: MemEffect = MemEffect::ArgMemRead;
const M_WRITE: MemEffect = MemEffect::Write;

const fn rt_io(
    idris_name: &'static str,
    symbol: &'static str,
    operands: &'static [NativeOperand],
    result: NativeResult,
    effects: Effects,
    mem_effect: MemEffect,
    allocates: bool,
    wasm64_ok: bool,
) -> RuntimeEntry {
    RuntimeEntry {
        entry: Entry::Direct,
        idris_name,
        symbol,
        operands,
        result,
        effects,
        mem_effect,
        allocates,
        wasm64_ok,
    }
}

const fn rt_pure(
    idris_name: &'static str,
    symbol: &'static str,
    operands: &'static [NativeOperand],
    result: NativeResult,
    effects: Effects,
    mem_effect: MemEffect,
    allocates: bool,
    wasm64_ok: bool,
) -> RuntimeEntry {
    RuntimeEntry {
        entry: Entry::DirectPure,
        idris_name,
        symbol,
        operands,
        result,
        effects,
        mem_effect,
        allocates,
        wasm64_ok,
    }
}

/// Complete catalog of `idris_rt_*` runtime exports.
/// `idris_name` uses dot-qualified stdlib paths (or `_internal.<name>`) for
/// `PackageKind::SealedRuntime` so `Service.idr` binds declarations directly
/// with zero duplicate frontend hook table.
/// `seal-runtime` intersects this table with symbols actually defined in the
/// compiled `idris_rt.thin.o` so native and freestanding `wasm64-unknown-unknown`
/// descriptors stay exact with zero dangling symbols.
pub const RUNTIME_CATALOG: &[RuntimeEntry] = &[
    // Console IO & exit
    rt_io("Prelude.IO.prim__putStr", "idris_rt_io_put_str", &[OP_STR_B], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("Prelude.IO.prim__putChar", "idris_rt_io_put_char", &[OP_CHAR], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("_internal.io_put_s", "idris_rt_io_put_s", &[OP_I64], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("_internal.io_put_u", "idris_rt_io_put_u", &[OP_U64], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("_internal.io_put_f64", "idris_rt_io_put_f64", &[OP_F64], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("_internal.io_put_big", "idris_rt_io_put_big", &[OP_BIG_B], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("Prelude.IO.prim__getStr", "idris_rt_io_get_line", &[], RES_STR, IO, M_WRITE, true, false),
    rt_io("_internal.io_get_byte", "idris_rt_io_get_byte", &[], RES_I32, IO, M_WRITE, false, false),
    rt_io("Prelude.IO.prim__getChar", "idris_rt_io_get_char", &[], RES_CHAR, IO, M_WRITE, false, false),
    rt_io("_internal.exit", "idris_rt_exit", &[OP_U8], RES_UNIT, EXIT, M_WRITE, false, false),
    // Strings & builders (shared native + wasm64)
    rt_pure("_internal.str_length", "idris_rt_str_length", &[OP_STR_B], RES_I64, PURE, M_ARG, false, true),
    rt_pure("Data.Buffer.stringByteLength", "idris_rt_str_bytes_length", &[OP_STR_B], RES_I64, PURE, M_ARG, false, true),
    rt_pure("Linear.String.Iterator.cursorWidth", "idris_rt_str_scalar_bytes", &[OP_CHAR], RES_I64, PURE, M_NONE, false, true),
    rt_pure("Linear.String.Iterator.cursorAt", "idris_rt_str_scalar_at", &[OP_STR_B, OP_I64], RES_CHAR, PURE, M_ARG, false, true),
    rt_pure("Linear.String.Iterator.cursorRest", "idris_rt_str_drop_bytes", &[OP_STR_B, OP_I64], RES_STR, PURE, M_WRITE, true, true),
    rt_pure("_internal.str_head", "idris_rt_str_head", &[OP_STR_B], RES_CHAR, PURE, M_ARG, false, true),
    rt_pure("_internal.str_tail", "idris_rt_str_tail", &[OP_STR_B], RES_STR, PURE, M_WRITE, true, true),
    rt_pure("_internal.str_index", "idris_rt_str_index", &[OP_STR_B, OP_I64], RES_CHAR, PURE, M_ARG, false, true),
    rt_pure("Linear.String.Iterator.strCharAt", "idris_rt_str_char_at", &[OP_STR_B, OP_I64], RES_CHAR, PURE, M_ARG, false, true),
    rt_pure("_internal.str_reverse", "idris_rt_str_reverse", &[OP_STR_B], RES_STR, PURE, M_WRITE, true, true),
    rt_pure("_internal.str_substr", "idris_rt_str_substr", &[OP_STR_B, OP_I64, OP_I64], RES_STR, PURE, M_WRITE, true, true),
    rt_pure("_internal.str_cmp", "idris_rt_str_cmp", &[OP_STR_B, OP_STR_B], RES_I32, PURE, M_READ, false, true),
    rt_pure("_internal.str_to_int", "idris_rt_str_to_int", &[OP_STR_B], RES_I64, PURE, M_READ, false, true),
    rt_pure("_internal.str_to_double", "idris_rt_str_to_double", &[OP_STR_B], RES_F64, PURE, M_READ, false, true),
    rt_pure("Data.String.isPrefixOf", "idris_rt_str_is_prefix", &[OP_STR_B, OP_STR_B], RES_BOOL, PURE, M_ARG, false, true),
    rt_pure("Data.String.isSuffixOf", "idris_rt_str_is_suffix", &[OP_STR_B, OP_STR_B], RES_BOOL, PURE, M_ARG, false, true),
    // BigInt & conversions (0-tagged 2x / ptr|1, shared native + wasm64)
    rt_pure("_internal.big_add", "idris_rt_big_add", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_add_slow", "idris_rt_big_add_slow", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_sub", "idris_rt_big_sub", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_sub_slow", "idris_rt_big_sub_slow", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_mul", "idris_rt_big_mul", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_mul_slow", "idris_rt_big_mul_slow", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_div", "idris_rt_big_div", &[OP_BIG_B, OP_BIG_B], RES_BIG, CRASH, M_WRITE, true, true),
    rt_pure("_internal.big_mod", "idris_rt_big_mod", &[OP_BIG_B, OP_BIG_B], RES_BIG, CRASH, M_WRITE, true, true),
    rt_pure("_internal.big_neg", "idris_rt_big_neg", &[OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_neg_slow", "idris_rt_big_neg_slow", &[OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_pred", "idris_rt_big_pred", &[OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_pred_slow", "idris_rt_big_pred_slow", &[OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_cmp", "idris_rt_big_cmp", &[OP_BIG_B, OP_BIG_B], RES_I32, PURE, M_READ, false, true),
    rt_pure("_internal.big_cmp_slow", "idris_rt_big_cmp_slow", &[OP_BIG_B, OP_BIG_B], RES_I32, PURE, M_READ, false, true),
    rt_pure("_internal.nat_from_big", "idris_rt_nat_from_big", &[OP_BIG_B], RES_BIG, PURE, M_WRITE, false, true),
    rt_pure("_internal.nat_from_big_slow", "idris_rt_nat_from_big_slow", &[OP_BIG_B], RES_BIG, PURE, M_WRITE, false, true),
    rt_pure("_internal.big_and", "idris_rt_big_and", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_or", "idris_rt_big_or", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_xor", "idris_rt_big_xor", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_shl", "idris_rt_big_shl", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_shr", "idris_rt_big_shr", &[OP_BIG_B, OP_BIG_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_from_int_s", "idris_rt_big_from_int_s", &[OP_I64], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_from_int_u", "idris_rt_big_from_int_u", &[OP_U64], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_to_int", "idris_rt_big_to_int", &[OP_BIG_B], RES_I64, PURE, M_READ, false, true),
    rt_pure("_internal.big_to_int_slow", "idris_rt_big_to_int_slow", &[OP_BIG_B], RES_I64, PURE, M_READ, false, true),
    rt_pure("_internal.big_from_double", "idris_rt_big_from_double", &[OP_F64], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.big_to_double", "idris_rt_big_to_double", &[OP_BIG_B], RES_F64, PURE, M_READ, false, true),
    rt_pure("_internal.big_from_str", "idris_rt_big_from_str", &[OP_STR_B], RES_BIG, PURE, M_WRITE, true, true),
    rt_pure("_internal.small_word", "idris_rt_small_word", &[OP_I64], RES_BIG, PURE, M_NONE, false, true),
    rt_pure("_internal.to_int", "idris_rt_to_int", &[OP_F64], RES_I64, PURE, M_NONE, false, true),
    // Buffer operations
    rt_io("Data.Buffer.prim__copyData", "idris_rt_io_buffer_copy", &[OP_BUF_B, OP_I64, OP_I64, OP_BUF_B, OP_I64], RES_UNIT, IO, M_WRITE, false, true),
    rt_io("Data.Buffer.prim__setString", "idris_rt_io_buffer_set_string", &[OP_BUF_B, OP_I64, OP_STR_B], RES_UNIT, IO, M_WRITE, false, true),
    rt_io("Data.Buffer.prim__getString", "idris_rt_io_buffer_get_string", &[OP_BUF_B, OP_I64, OP_I64], RES_STR, IO, M_WRITE, true, true),
    rt_io("System.File.Buffer.prim__readBufferData", "idris_rt_io_read_bytes", &[OP_HANDLE_B, OP_BUF_B, OP_I64, OP_I64], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Buffer.prim__writeBufferData", "idris_rt_io_write_bytes", &[OP_HANDLE_B, OP_BUF_B, OP_I64, OP_I64], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.ReadWrite.prim__eof", "idris_rt_io_eof", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    // System info, file, pipe, dir, env, term, clock, process
    rt_pure("System.Info.prim__os", "idris_rt_io_os", &[], RES_STR, PURE, M_NONE, false, true),
    rt_pure("System.Info.prim__codegen", "idris_rt_io_codegen", &[], RES_STR, PURE, M_NONE, false, true),
    rt_io("System.prim__getArgCount", "idris_rt_io_arg_count", &[], RES_I64, PURE, M_READ, false, false),
    rt_io("System.prim__getArg", "idris_rt_io_arg", &[OP_I64], RES_STR, PURE, M_WRITE, true, false),
    rt_io("System.Errno.prim__strerror", "idris_rt_io_strerror", &[OP_I64], RES_STR, PURE, M_WRITE, true, false),
    rt_io("System.Errno.prim__getErrno", "idris_rt_io_errno", &[], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Handle.prim__open", "idris_rt_io_file_open", &[OP_STR_B, OP_STR_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.File.Handle.prim__close", "idris_rt_io_file_close", &[OP_HANDLE_B], RES_UNIT, IO_WAIT, M_WRITE, false, false),
    rt_io("System.File.Error.prim__error", "idris_rt_io_file_error", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Error.prim__fileErrno", "idris_rt_io_file_errno", &[], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.ReadWrite.prim__readLine", "idris_rt_io_file_read_line", &[OP_HANDLE_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.File.ReadWrite.prim__readChars", "idris_rt_io_file_read_chars", &[OP_I64, OP_HANDLE_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.File.ReadWrite.prim__readChar", "idris_rt_io_file_read_char", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.ReadWrite.prim__writeLine", "idris_rt_io_file_write_line", &[OP_HANDLE_B, OP_STR_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Process.prim__flush", "idris_rt_io_file_flush", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.ReadWrite.prim__seekLine", "idris_rt_io_file_seek_line", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.ReadWrite.prim__removeFile", "idris_rt_io_file_remove", &[OP_STR_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Rename.prim__rename", "idris_rt_io_file_rename", &[OP_STR_B, OP_STR_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Meta.prim__fileSize", "idris_rt_io_file_size", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Meta.prim__fPoll", "idris_rt_io_file_poll", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Meta.prim__fileIsTTY", "idris_rt_io_file_is_tty", &[OP_HANDLE_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.File.Meta.prim__fileTime", "idris_rt_io_file_time", &[OP_HANDLE_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.File.Meta.prim__filetimeAccessTimeSec", "idris_rt_handle_file_time_atime_sec", &[OP_HANDLE_B], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Meta.prim__filetimeAccessTimeNsec", "idris_rt_handle_file_time_atime_nsec", &[OP_HANDLE_B], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Meta.prim__filetimeModifiedTimeSec", "idris_rt_handle_file_time_mtime_sec", &[OP_HANDLE_B], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Meta.prim__filetimeModifiedTimeNsec", "idris_rt_handle_file_time_mtime_nsec", &[OP_HANDLE_B], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Meta.prim__filetimeStatusTimeSec", "idris_rt_handle_file_time_ctime_sec", &[OP_HANDLE_B], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Meta.prim__filetimeStatusTimeNsec", "idris_rt_handle_file_time_ctime_nsec", &[OP_HANDLE_B], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Permissions.prim__chmod", "idris_rt_io_file_chmod", &[OP_STR_B, OP_I64], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__currentDir", "idris_rt_io_dir_current", &[], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__changeDir", "idris_rt_io_dir_change", &[OP_STR_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__createDir", "idris_rt_io_dir_create", &[OP_STR_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__removeDir", "idris_rt_io_dir_remove", &[OP_STR_B], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__openDir", "idris_rt_io_dir_open", &[OP_STR_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__closeDir", "idris_rt_io_dir_close", &[OP_HANDLE_B], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__dirEntry", "idris_rt_io_dir_entry", &[OP_HANDLE_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.Directory.prim__dirEntryError", "idris_rt_io_dir_entry_error", &[OP_HANDLE_B], RES_I64, IO, M_READ, false, false),
    rt_io("System.prim__getEnv", "idris_rt_io_env_get", &[OP_STR_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.prim__getEnvPair", "idris_rt_io_env_pair", &[OP_I64], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.prim__setEnv", "idris_rt_io_env_set", &[OP_STR_B, OP_STR_B, OP_I64], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.prim__unsetEnv", "idris_rt_io_env_unset", &[OP_STR_B], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.prim__sleep", "idris_rt_io_sleep", &[OP_I64], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("System.prim__usleep", "idris_rt_io_usleep", &[OP_I64], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("System.prim__time", "idris_rt_io_time", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.prim__getPID", "idris_rt_io_pid", &[], RES_I64, IO, M_READ, false, false),
    rt_io("System.prim__enableRawMode", "idris_rt_io_term_raw", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.prim__resetRawMode", "idris_rt_io_term_reset", &[], RES_UNIT, IO, M_WRITE, false, false),
    rt_io("System.Term.prim__getTermCols", "idris_rt_io_term_cols", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Term.prim__getTermLines", "idris_rt_io_term_lines", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Term.prim__setupTerm", "idris_rt_io_setup_term", &[], RES_UNIT, IO, M_NONE, false, false),
    rt_io("System.Clock.prim__clockTimeMonotonic", "idris_rt_io_clock_monotonic", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Clock.prim__clockTimeUtc", "idris_rt_io_clock_utc", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Clock.prim__clockTimeProcess", "idris_rt_io_clock_process", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("System.Clock.prim__clockTimeThread", "idris_rt_io_clock_thread", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("_internal.clock_gc_none", "idris_rt_io_clock_gc_none", &[], RES_I64, IO, M_NONE, false, false),
    rt_io("System.Clock.prim__osClockValid", "idris_rt_io_clock_valid", &[OP_I64], RES_I64, IO, M_NONE, false, false),
    rt_io("System.Clock.prim__osClockSecond", "idris_rt_io_clock_sec", &[OP_I64], RES_U64, IO, M_NONE, false, false),
    rt_io("System.Clock.prim__osClockNanosecond", "idris_rt_io_clock_nsec", &[OP_I64], RES_U64, IO, M_NONE, false, false),
    rt_pure("_internal.handle_string", "idris_rt_handle_string", &[OP_HANDLE_B], RES_STR, IO, M_WRITE, false, false),
    rt_pure("Prelude.IO.prim__getString", "idris_rt_handle_get_string", &[OP_HANDLE_B], RES_STR, Effects { io: true, crash: true, diverge: false, exit: false, wait: false }, M_WRITE, false, false),
    rt_io("System.FFI.prim__free", "idris_rt_io_handle_free", &[OP_HANDLE_B], RES_UNIT, IO, M_WRITE, false, false),
    rt_pure("_internal.handle_holds_string", "idris_rt_handle_holds_string", &[OP_HANDLE_B], RES_BOOL, IO, M_READ, false, false),
    rt_io("System.Info.prim__getNProcessors", "idris_rt_io_n_processors", &[], RES_I64, IO, M_READ, false, false),
    rt_io("System.File.Process.prim__popen", "idris_rt_io_pipe_open", &[OP_STR_B, OP_STR_B], RES_HANDLE, IO, M_WRITE, false, false),
    rt_io("System.File.Process.prim__pclose", "idris_rt_io_pipe_close", &[OP_HANDLE_B], RES_I64, IO_WAIT, M_WRITE, false, false),
    rt_io("Concurrent.Process.prim__grant", "idris_rt_io_grant", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("Concurrent.Process.prim__jobs", "idris_rt_io_jobs", &[OP_STR_B], RES_STR, IO_WAIT, M_WRITE, true, false),
    rt_io("Concurrent.Shard.prim__physicalLink", "idris_rt_physical_link", &[], RES_I64, IO, M_WRITE, false, false),
    rt_io("Concurrent.Shard.prim__physicalInput", "idris_rt_physical_input", &[OP_U64], RES_U64, IO, M_WRITE, false, false),
    rt_io("Concurrent.Shard.prim__physicalReply", "idris_rt_physical_reply", &[OP_I64, OP_I64, OP_U64, OP_U64, OP_BUF_B], RES_I64, IO_WAIT, M_WRITE, false, false),
    // KT128 (KangarooTwelve, shared native + wasm64)
    rt_io("Hash.KT128.Internal.prim__kt128Init", "idris_rt_kt128_init", &[OP_BUF_B, OP_I64], RES_UNIT, IO, M_WRITE, false, true),
    rt_io("Hash.KT128.Internal.prim__kt128Update", "idris_rt_kt128_update", &[OP_BUF_B, OP_BUF_B, OP_I64, OP_I64], RES_UNIT, IO, M_WRITE, false, true),
    rt_io("Hash.KT128.Internal.prim__kt128Finalize", "idris_rt_kt128_finalize", &[OP_BUF_B, OP_BUF_B], RES_UNIT, IO, M_WRITE, false, true),
    rt_io("Hash.KT128.Internal.prim__kt128Oneshot", "idris_rt_kt128_oneshot", &[OP_BUF_B, OP_I64, OP_I64, OP_BUF_B, OP_I64, OP_I64, OP_BUF_B], RES_UNIT, IO, M_WRITE, false, true),
];

/// Build a sealed `idris_rt.r2i` (`R2I\x06`, `PackageKind::SealedRuntime`) matching
/// the exact `idris_rt.thin.o` artifact bytes and target (`native` or `wasm64-unknown-unknown`).
pub fn build_runtime_r2i(
    target: &str,
    artifact_name: &str,
    artifact_bytes: &[u8],
    defined_symbols: Option<&BTreeSet<String>>,
    frames: &BTreeMap<String, FrameObservation>,
    module: &str,
) -> Result<Vec<u8>, Refusal> {
    if !crate::native::target_matches(target) {
        return RefusalReason::TargetMismatch.err(
            format!("unsupported target `{target}` for sealed runtime descriptor"),
            "idris_rt.r2i",
            "pass a supported native LLVM triple or `wasm64-unknown-unknown`",
        );
    }
    if !crate::native::is_valid_artifact_basename(artifact_name) {
        return RefusalReason::InvalidManifest.err(
            format!("invalid runtime artifact basename `{artifact_name}`"),
            "idris_rt.r2i",
            "pass a basename such as `idris_rt.thin.o` or `libidris_rt.a`",
        );
    }
    let is_wasm = crate::ir::is_wasm64_target(target);
    let default_frame = FrameObservation {
        fixed_bytes: 0,
        has_calls: false,
        has_tail_call: false,
        has_opaque_sp_adjustment: false,
    };
    let mut operations = Vec::new();
    for entry in RUNTIME_CATALOG {
        if is_wasm && !entry.wasm64_ok {
            continue;
        }
        if let Some(defined) = defined_symbols
            && !defined.contains(entry.symbol)
        {
            continue;
        }
        let local_frame = frames.get(entry.symbol).copied().unwrap_or(default_frame);
        operations.push(NativeDescriptor {
            entry: entry.entry,
            symbol_name: entry.symbol.to_owned(),
            idris_name: entry.idris_name.to_owned(),
            operands: entry.operands.to_vec(),
            result: entry.result,
            effects: entry.effects,
            mem_effect: entry.mem_effect,
            allocates: entry.allocates,
            local_frame,
        });
    }
    if operations.is_empty() {
        return RefusalReason::AbiMismatch.err(
            "no catalogued `idris_rt_*` symbols matched the runtime artifact",
            artifact_name,
            "verify `idris_rt.thin.o` defines runtime exports for the selected target",
        );
    }
    let pkg = R2iPackage {
        kind: PackageKind::SealedRuntime,
        target: target.to_owned(),
        digest: sha256_bytes(artifact_bytes),
        artifact: artifact_name.to_owned(),
        module: module.to_owned(),
        operations,
        reactor: false,
        helpers: BTreeMap::new(),
    };
    let bytes = encode_imports(&pkg);
    // Parse at the boundary once to guarantee emitted bytes satisfy every v6 invariant.
    crate::native::decode_imports(&bytes)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::decode_imports;

    #[test]
    fn builds_valid_native_and_wasm64_runtime_r2i() {
        let native_bytes = build_runtime_r2i(
            "arm64-apple-macosx14.0",
            "idris_rt.thin.o",
            b"native-thin-o",
            None,
            &BTreeMap::new(),
            "Idris.Runtime",
        )
        .expect("native idris_rt.r2i");
        let native = decode_imports(&native_bytes).expect("decode native idris_rt.r2i");
        assert_eq!(native.kind, PackageKind::SealedRuntime);
        assert!(native.operations.iter().any(|op| op.symbol_name == "idris_rt_io_file_open"));
        assert!(native.operations.iter().any(|op| op.symbol_name == "idris_rt_io_os"));
        assert!(native.operations.iter().any(|op| op.symbol_name == "idris_rt_big_add_slow"));

        let wasm_bytes = build_runtime_r2i(
            "wasm64-unknown-unknown",
            "idris_rt.thin.o",
            b"wasm64-thin-o",
            None,
            &BTreeMap::new(),
            "Idris.Runtime",
        )
        .expect("wasm64 idris_rt.r2i");
        let wasm = decode_imports(&wasm_bytes).expect("decode wasm64 idris_rt.r2i");
        assert_eq!(wasm.target, "wasm64-unknown-unknown");
        assert!(wasm.operations.iter().all(|op| !op.symbol_name.starts_with("idris_rt_io_file_")));
        assert!(wasm.operations.iter().any(|op| op.symbol_name == "idris_rt_kt128_oneshot"));
        assert!(wasm.operations.iter().any(|op| op.symbol_name == "idris_rt_str_is_prefix"));

        let mut subset = BTreeSet::new();
        subset.insert("idris_rt_str_length".to_owned());
        subset.insert("idris_rt_io_os".to_owned());
        let filtered = build_runtime_r2i(
            "x86_64-unknown-linux-gnu",
            "idris_rt.thin.o",
            b"linux-thin-o",
            Some(&subset),
            &BTreeMap::new(),
            "Idris.Runtime",
        )
        .expect("filtered idris_rt.r2i");
        let decoded = decode_imports(&filtered).unwrap();
        assert_eq!(decoded.operations.len(), 2);
    }
}
