// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Pure structural properties (Props) computed from UOp graphs and TypeEnv:
// flow-insensitive intervals, local & SCC interprocedural 5-bit effects,
// reverse use-lists, cost, has_effectful_drop, is_send, and covered_promise.
#ifndef IDR_PROPS_H
#define IDR_PROPS_H

#include "UOp.h"

#include <cstdint>
#include <limits>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace idr {

struct Interval {
  int64_t lo = std::numeric_limits<int64_t>::min();
  int64_t hi = std::numeric_limits<int64_t>::max();
  bool known = false;

  static Interval top() { return Interval{}; }
  static Interval point(int64_t v) { return Interval{v, v, true}; }
  static Interval range(int64_t a, int64_t b) {
    return a <= b ? Interval{a, b, true} : Interval{};
  }
  bool containsZero() const { return !known || (lo <= 0 && hi >= 0); }
  bool isNonZero() const { return known && (hi < 0 || lo > 0); }
  bool isWithin(int64_t a, int64_t b) const { return known && lo >= a && hi <= b; }
};

struct NodeProps {
  uint8_t effects = EFF_NONE;
  bool hasEffectfulDrop = false;
  bool isSend = true;
  bool coveredPromise = false;
  uint32_t cost = 1;
  Interval interval;
};

struct FnProps {
  std::vector<NodeProps> nodes; // indexed by UOpId
  std::vector<std::vector<UOpId>> uses; // reverse uses indexed by UOpId
  uint8_t fnEffects = EFF_NONE;
};

struct ModuleProps {
  std::vector<FnProps> fns; // indexed by fn index in UIRModule::fns
  std::vector<bool> sumHasDrop; // indexed by sum position in UIRModule::sums
  std::vector<bool> sumIsSend;
  std::vector<bool> sumCoveredPromise;

  bool tyHasEffectfulDrop(const UIRModule &mod, const Ty &t) const;
  bool tyIsSend(const UIRModule &mod, const Ty &t) const;
  bool tyCoveredPromise(const UIRModule &mod, const Ty &t) const;
};

// Compute exact Knaster-Tarski type-DAG fixpoints + SCC interprocedural
// 5-bit fn_effects + per-node Props + reverse use arrays.
ModuleProps analyzeModule(const UIRModule &mod);
FnProps analyzeFn(const FnGraph &fg, const UIRModule *mod = nullptr);
FnProps analyzeFnWithProps(const FnGraph &fg, const UIRModule &mod, const ModuleProps &mp,
                           const std::unordered_map<std::string_view, uint8_t> &effMap);

} // namespace idr

#endif // IDR_PROPS_H
