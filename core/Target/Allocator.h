// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The runtime's allocator as program code meets it: the functions that give
// a fresh block, the specification's allocating helpers, whose result kind
// in the list the lowering declares from is Fresh, and the frees that take
// one back (Frees). Each stays a call while a program is optimized, so
// every pass sees an allocation give a block no pointer reaches and a free
// end one, and is inlined into every caller after them: the link joins
// their bodies as program code (linkRuntime), and optimize's last step
// inlines them.

#ifndef IDR_TARGET_ALLOCATOR_H
#define IDR_TARGET_ALLOCATOR_H

// The runtime's table names, beside each function, the op of ours whose
// meaning it is, so the table reads the dialect's op classes.
#include "idr/IR/IdrDialect.h"
#include "idr/IR/Generated/RuntimeAbi.h.inc"

#include <algorithm>
#include <array>
#include <cstddef>
#include <string_view>

namespace idr::target {

constexpr bool givesFresh(const runtime::Function &function) {
  return function.result == runtime::ResultKind::Fresh;
}

constexpr bool frees(const runtime::Function &function) {
  return function.result == runtime::ResultKind::Frees;
}

// One of the allocator's: it gives a fresh block or takes one back.
constexpr bool ofTheAllocator(const runtime::Function &function) {
  return givesFresh(function) || frees(function);
}

// A free takes back the block its first operand points to, a cell's
// address, never null or a cell's or null.
static_assert(std::ranges::all_of(runtime::functions,
                                  [](const runtime::Function &function) {
                                    return !frees(function) ||
                                           (!function.operands.empty() &&
                                            (function.operands.front() ==
                                                 runtime::OperandKind::Cell ||
                                             function.operands.front() ==
                                                 runtime::OperandKind::MaybeCell));
                                  }),
              "a free takes the block it frees as its first operand, a cell's address");

// Their symbols, in the list's order: a constant of the build.
inline constexpr auto allocatorHelpers = [] {
  std::array<std::string_view, std::ranges::count_if(runtime::functions, ofTheAllocator)>
      symbols{};
  std::size_t next = 0;
  for (const runtime::Function &function : runtime::functions)
    if (ofTheAllocator(function))
      symbols[next++] = function.symbol;
  return symbols;
}();

} // namespace idr::target

#endif // IDR_TARGET_ALLOCATOR_H
