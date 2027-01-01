// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

// The transfer vector and records shared by mold's ELF driver and LLVM.
// Both supported ELF targets have 64-bit pointers and little-endian symbols.
#pragma once
#include <cstdint>

enum ld_plugin_status { LDPS_OK, LDPS_NO_SYMS, LDPS_BAD_HANDLE, LDPS_ERR };
enum ld_plugin_level { LDPL_INFO, LDPL_WARNING, LDPL_ERROR, LDPL_FATAL };
enum { LDPO_REL, LDPO_EXEC, LDPO_DYN };
enum { LDPK_DEF, LDPK_WEAKDEF, LDPK_UNDEF, LDPK_WEAKUNDEF, LDPK_COMMON };
enum { LDPV_DEFAULT, LDPV_PROTECTED, LDPV_INTERNAL, LDPV_HIDDEN };
enum ld_plugin_symbol_resolution {
  LDPR_UNKNOWN, LDPR_UNDEF, LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY,
  LDPR_PREEMPTED_REG, LDPR_PREEMPTED_IR, LDPR_RESOLVED_IR, LDPR_RESOLVED_EXEC,
  LDPR_RESOLVED_DYN, LDPR_PREVAILING_DEF_IRONLY_EXP
};
enum {
  LDPT_NULL = 0, LDPT_LINKER_OUTPUT = 3, LDPT_OPTION = 4,
  LDPT_REGISTER_CLAIM_FILE_HOOK = 5, LDPT_REGISTER_ALL_SYMBOLS_READ_HOOK = 6,
  LDPT_REGISTER_CLEANUP_HOOK = 7, LDPT_ADD_SYMBOLS = 8,
  LDPT_ADD_INPUT_FILE = 10, LDPT_MESSAGE = 11, LDPT_GET_INPUT_FILE = 12,
  LDPT_RELEASE_INPUT_FILE = 13, LDPT_OUTPUT_NAME = 15,
  LDPT_SET_EXTRA_LIBRARY_PATH = 16, LDPT_GET_VIEW = 18, LDPT_GET_SYMBOLS_V2 = 25
};

struct ld_plugin_input_file {
  const char *name;
  int fd;
  uint64_t offset, filesize;
  void *handle;
};
struct ld_plugin_symbol {
  char *name, *version;
  uint8_t def, symbol_type, section_kind, padding;
  int32_t visibility;
  uint64_t size;
  char *comdat_key;
  int32_t resolution;
};

using ld_plugin_message = ld_plugin_status (*)(int, const char *, ...);
using ld_plugin_get_view = ld_plugin_status (*)(const void *, const void **);
using ld_plugin_add_symbols = ld_plugin_status (*)(void *, int, const ld_plugin_symbol *);
using ld_plugin_get_symbols = ld_plugin_status (*)(const void *, int, ld_plugin_symbol *);
using ld_plugin_get_input_file = ld_plugin_status (*)(const void *, ld_plugin_input_file *);
using ld_plugin_release_input_file = ld_plugin_status (*)(const void *);
using ld_plugin_add_input_file = ld_plugin_status (*)(const char *);
using ld_plugin_set_extra_library_path = ld_plugin_status (*)(const char *);
using ld_plugin_register_claim_file =
    ld_plugin_status (*)(ld_plugin_status (*)(const ld_plugin_input_file *, int *));
using ld_plugin_register_all_symbols_read = ld_plugin_status (*)(ld_plugin_status (*)());
using ld_plugin_register_cleanup = ld_plugin_register_all_symbols_read;

struct ld_plugin_tv {
  int tv_tag;
  union {
    int tv_val;
    const char *tv_string;
    ld_plugin_message tv_message;
    ld_plugin_register_claim_file tv_register_claim_file;
    ld_plugin_register_all_symbols_read tv_register_all_symbols_read;
    ld_plugin_register_cleanup tv_register_cleanup;
    ld_plugin_get_input_file tv_get_input_file;
    ld_plugin_release_input_file tv_release_input_file;
    ld_plugin_add_symbols tv_add_symbols;
    ld_plugin_get_symbols tv_get_symbols;
    ld_plugin_add_input_file tv_add_input_file;
    ld_plugin_set_extra_library_path tv_set_extra_library_path;
    ld_plugin_get_view tv_get_view;
  } tv_u;
};
static_assert(sizeof(ld_plugin_input_file) == 40);
static_assert(sizeof(ld_plugin_symbol) == 48);
static_assert(sizeof(ld_plugin_tv) == 16);
