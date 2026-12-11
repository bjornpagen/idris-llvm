// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Single-source external runtime symbol table (IDs 0..108) and lookup helpers.

#include "UOp/ExtSym.h"

#include <array>
#include <utility>

namespace idr {

namespace {

enum SymFlag : uint16_t {
  kIo = EFF_IO, kEx = EFF_EXIT,
  kMR = 1u << 5, kMA = 2u << 5, kMW = 3u << 5,
  kAl = 1u << 7, kFk = 1u << 8, kFl = 1u << 9, kRc = 1u << 10, kNr = 1u << 11, kIn = 1u << 12,
  kIoW = kIo | kMW, kIoR = kIo | kMR, kBgW = kMW | kAl | kFl, kBgIn = kBgW | kIn, kStA = kMA | kFl,
};

struct SymRow { std::string_view name; const char *sig; uint16_t f; };

constexpr std::array<SymRow, 109> kRows = {{
    {"idris_rt_io_put_str", "s>v", kIoW}, {"idris_rt_io_put_char", "c>v", kIoW},
    {"idris_rt_io_put_s", "l>v", kIoW}, {"idris_rt_exit", "b>v", kEx | kMW | kNr},
    {"idris_rt_str_length", "s>l", kStA}, {"idris_rt_str_bytes_length", "s>l", kStA},
    {"idris_rt_str_scalar_bytes", "c>l", kFl}, {"idris_rt_str_freeze", "R>s", kMW},
    {"idris_rt_big_add", "gg>g", kBgIn}, {"idris_rt_big_cmp", "gg>i", kMR | kFl | kIn},
    {"idris_rt_nat_from_big", "g>g", kMW | kFl | kRc | kIn}, {"idris_rt_to_int", "d>l", kFl},
    {"idris_rt_arena_open", "l>h", kMW | kAl}, {"idris_rt_arena_close", "H>v", kMW},
    {"idris_rt_memref_copy", "lihh>v", kMW}, {"idris_rt_shard_fork", "K>h", kIoW | kAl | kFk},
    {"idris_rt_big_sub", "gg>g", kBgIn}, {"idris_rt_big_mul", "gg>g", kBgIn},
    {"idris_rt_big_div", "gg>g", kBgW}, {"idris_rt_big_mod", "gg>g", kBgW},
    {"idris_rt_big_neg", "g>g", kBgIn}, {"idris_rt_big_and", "gg>g", kBgW},
    {"idris_rt_big_or", "gg>g", kBgW}, {"idris_rt_big_xor", "gg>g", kBgW},
    {"idris_rt_big_shl", "gg>g", kBgW}, {"idris_rt_big_shr", "gg>g", kBgW},
    {"idris_rt_big_from_double", "d>g", kBgW}, {"idris_rt_big_to_double", "g>d", kMR | kFl},
    {"idris_rt_big_from_str", "s>g", kBgW}, {"idris_rt_str_head", "s>c", kStA},
    {"idris_rt_str_tail", "s>s", kBgW}, {"idris_rt_str_index", "sl>c", kStA},
    {"idris_rt_str_reverse", "s>s", kBgW}, {"idris_rt_str_substr", "sll>s", kBgW},
    {"idris_rt_str_cmp", "ss>i", kMR | kFl}, {"idris_rt_str_to_int", "s>l", kMR | kFl},
    {"idris_rt_str_to_double", "s>d", kMR | kFl}, {"idris_rt_io_get_line", ">s", kIoW | kAl},
    {"idris_rt_io_get_byte", ">i", kIoW}, {"idris_rt_io_put_u", "u>v", kIoW},
    {"idris_rt_io_put_f64", "d>v", kIoW}, {"idris_rt_io_put_big", "g>v", kIoW},
    {"idris_rt_big_from_int_s", "l>g", kBgIn}, {"idris_rt_big_from_int_u", "u>g", kBgIn},
    {"idris_rt_big_to_int", "g>l", kMR | kFl | kIn}, {"idris_rt_io_arg_count", ">l", kMR},
    {"idris_rt_io_arg", "l>s", kMW | kAl}, {"idris_rt_big_pred", "g>g", kBgIn},
    {"idris_rt_small_word", "l>g", kFl | kIn}, {"idris_rt_str_scalar_at", "sl>c", kStA},
    {"idris_rt_str_drop_bytes", "sl>s", kBgW}, {"idris_rt_io_strerror", "l>s", kMW | kAl},
    {"idris_rt_io_buffer_copy", "fllfl>v", kIoW}, {"idris_rt_io_buffer_set_string", "fls>v", kIoW},
    {"idris_rt_io_buffer_get_string", "fll>s", kIoW | kAl}, {"idris_rt_io_read_bytes", "hfll>l", kIoW},
    {"idris_rt_io_write_bytes", "hfll>l", kIoW}, {"idris_rt_io_eof", "h>l", kIoW},
    {"idris_rt_io_file_open", "ss>h", kIoW}, {"idris_rt_io_file_close", "h>v", kIoW},
    {"idris_rt_io_file_error", "h>l", kIoW}, {"idris_rt_io_file_errno", ">l", kIoR},
    {"idris_rt_io_file_read_line", "h>h", kIoW}, {"idris_rt_io_file_read_chars", "lh>h", kIoW},
    {"idris_rt_io_file_read_char", "h>l", kIoW}, {"idris_rt_io_file_write_line", "hs>l", kIoW},
    {"idris_rt_io_file_flush", "h>l", kIoW}, {"idris_rt_io_file_seek_line", "h>l", kIoW},
    {"idris_rt_io_file_remove", "s>l", kIoW}, {"idris_rt_io_file_size", "h>l", kIoW},
    {"idris_rt_io_file_poll", "h>l", kIoW}, {"idris_rt_io_file_is_tty", "h>l", kIoW},
    {"idris_rt_io_file_time", "h>h", kIoW}, {"idris_rt_handle_file_time_atime_sec", "h>l", kMR},
    {"idris_rt_handle_file_time_atime_nsec", "h>l", kMR}, {"idris_rt_handle_file_time_mtime_sec", "h>l", kMR},
    {"idris_rt_handle_file_time_mtime_nsec", "h>l", kMR}, {"idris_rt_handle_file_time_ctime_sec", "h>l", kMR},
    {"idris_rt_handle_file_time_ctime_nsec", "h>l", kMR}, {"idris_rt_io_file_chmod", "sl>l", kIoW},
    {"idris_rt_io_dir_current", ">h", kIoW}, {"idris_rt_io_dir_change", "s>l", kIoW},
    {"idris_rt_io_dir_create", "s>l", kIoW}, {"idris_rt_io_dir_remove", "s>v", kIoW},
    {"idris_rt_io_dir_open", "s>h", kIoW}, {"idris_rt_io_dir_close", "h>v", kIoW},
    {"idris_rt_io_dir_entry", "h>h", kIoW}, {"idris_rt_io_env_get", "s>h", kIoW},
    {"idris_rt_io_env_pair", "l>h", kIoW}, {"idris_rt_io_env_set", "ssl>l", kIoW},
    {"idris_rt_io_env_unset", "s>l", kIoW}, {"idris_rt_io_sleep", "l>v", kIoW},
    {"idris_rt_io_usleep", "l>v", kIoW}, {"idris_rt_io_time", ">l", kIoW},
    {"idris_rt_io_pid", ">l", kIoR}, {"idris_rt_io_term_raw", ">l", kIoW},
    {"idris_rt_io_term_reset", ">v", kIoW}, {"idris_rt_io_term_cols", ">l", kIoW},
    {"idris_rt_io_term_lines", ">l", kIoW}, {"idris_rt_io_errno", ">l", kIoR},
    {"idris_rt_io_clock_monotonic", ">l", kIoW}, {"idris_rt_io_clock_utc", ">l", kIoW},
    {"idris_rt_io_clock_process", ">l", kIoW}, {"idris_rt_io_clock_thread", ">l", kIoW},
    {"idris_rt_handle_string", "h>s", kIoW | kRc}, {"idris_rt_io_handle_free", "h>v", kIoW},
    {"idris_rt_handle_holds_string", "h>z", kMR}, {"idris_rt_io_n_processors", ">l", kIoR},
    {"idris_rt_ioarray_len", "a>l", kStA},
}};

Ty decodeSigTy(char c) {
  switch (c) {
  case 'v': return Ty::unit();    case 'z': return Ty::boolean(); case 'b': return Ty::u8();
  case 'i': return Ty::i32();     case 'l': return Ty::i64();     case 'u': return Ty::u64();
  case 'd': return Ty::f64();     case 'c': return Ty::ch();      case 'g': return Ty::big();
  case 's': return Ty::str();     case 'r': case 'R': return Ty::builder();
  case 'h': case 'H': return Ty::handle(); case 'f': return Ty::buffer();
  case 'k': case 'K': return Ty::closure(0); case 'a': return Ty::ioarray(Ty::unit());
  default: return Ty::unit();
  }
}

std::vector<ExtSym> buildCoreExtSyms() {
  std::vector<ExtSym> syms;
  syms.reserve(kRows.size());
  for (uint32_t id = 0; id < kRows.size(); ++id) {
    const SymRow &r = kRows[id];
    std::vector<FnParam> ps;
    const char *p = r.sig;
    for (; *p && *p != '>'; ++p) {
      const bool owned = (*p >= 'A' && *p <= 'Z');
      ps.push_back({decodeSigTy(*p), owned ? OwnershipMode::Owned : OwnershipMode::Borrow});
    }
    const Ty ret = (*p == '>' && p[1]) ? decodeSigTy(p[1]) : Ty::unit();
    syms.push_back({id, r.name, std::move(ps), ret, static_cast<uint8_t>(r.f & 0x1Fu),
                    static_cast<MemEffect>((r.f >> 5) & 3u), (r.f & kAl) != 0, (r.f & kFk) != 0,
                    false, (r.f & kFl) != 0, (r.f & kRc) != 0, (r.f & kNr) != 0, false, (r.f & kIn) != 0});
  }
  return syms;
}

} // namespace

const std::vector<ExtSym> &coreExtSyms() { static const auto kSyms = buildCoreExtSyms(); return kSyms; }

const ExtSym *lookupExtSym(uint32_t symId) {
  const auto &syms = coreExtSyms();
  if (symId < syms.size() && syms[symId].symId == symId) return &syms[symId];
  for (const auto &s : syms) if (s.symId == symId) return &s;
  return nullptr;
}

const ExtSym *lookupExtSymByName(std::string_view name) {
  for (const auto &s : coreExtSyms()) if (s.name == name) return &s;
  return nullptr;
}

const ExtSym *resolveExtSym(const ArgPayload &arg) {
  if (!arg.name.empty()) if (const ExtSym *byName = lookupExtSymByName(arg.name)) return byName;
  return lookupExtSym(arg.a);
}

} // namespace idr
