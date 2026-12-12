// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Runs a C++ property suite on the runtime's initialized heap and stack.
#pragma once

#include "checked.h"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

namespace prop {

inline uint64_t held() { return prop_held(); }

inline int onRuntime(int argc, char **argv, const char *name, int (*fn)(int, char **)) {
  struct Context {
    int argc;
    char **argv;
    int (*fn)(int, char **);
    int status;
    uint64_t leaked;
  };
  Context ctx{argc, argv, fn, 1, 0};
  // Generous stack for property harnesses holding model arrays and GMP temps.
  idris_rt_stack_plan plan{4u * 1024u * 1024u, 64u * 1024u, 64u * 1024u};
  auto entry = [](void *arg) {
    auto &c = *static_cast<Context *>(arg);
    c.status = c.fn(c.argc, c.argv);
    c.leaked = prop_held();
  };
  if (idris_rt_run_on_stack(entry, &ctx, &plan, name, strlen(name)) != IDRIS_RT_RAN) {
    fprintf(stderr, "%s: failed to initialize runtime stack\n", name);
    return 111;
  }
  if (ctx.status == 0 && ctx.leaked != 0) {
    fprintf(stderr, "%s: fatal: internal error: cells live at the end: %llu\n", name,
            static_cast<unsigned long long>(ctx.leaked));
    return 1;
  }
  return ctx.status;
}

} // namespace prop
