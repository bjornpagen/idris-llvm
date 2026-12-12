// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Exposes the checked runtime's live cell count to C and C++ tests.
#include "idris_rt.h"

#include <stdint.h>

extern "C" uint64_t prop_held(void) { return idris_rt_cells_held(); }
