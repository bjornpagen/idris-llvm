// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Compile just the selected target's kernels. The final class keeps calls
// direct so stack analysis can account for each callee. The Rust startup
// check rejects processors that cannot execute these kernels.
#pragma once

#include IDRIS_RT_SIMDUTF_HEADER

#include <type_traits>

namespace rt::strings {

using Utf8 = IDRIS_RT_SIMDUTF_CLASS;

static_assert(std::is_final_v<Utf8>,
              "a call through the implementation's class is direct only when it is final");

// A constant: its constructor only names the implementation, so it is
// initialized when the program is built and never at run time.
inline constexpr Utf8 utf8{};

} // namespace rt::strings
