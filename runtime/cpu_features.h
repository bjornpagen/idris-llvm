// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Each feature has a bit in the program record, a compiler-rt test name
// and an LLVM feature spelling. Startup and diagnostics use the same order.
#pragma once

#ifndef IDRIS_RT_CPU_FEATURES_FILE
#error "the target entry must name its CPU feature list"
#endif
#include IDRIS_RT_CPU_FEATURES_FILE
