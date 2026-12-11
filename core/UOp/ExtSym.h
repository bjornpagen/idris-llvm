// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// External runtime / foreign / shard-fork symbol registry.
#ifndef IDR_UOP_EXTSYM_H
#define IDR_UOP_EXTSYM_H

#include "UOp/Graph.h"

#include <string_view>
#include <vector>

namespace idr {

enum class BuiltinSym : uint16_t {
  StrBytesLen = 5,
  StrScalarBytes = 6,
  StrFreeze = 7,
  BigAdd = 8,
  BigCmp = 9,
  NatFromBig = 10,
  BigFromIntS = 42,
  BigFromIntU = 43,
  BigToInt = 44,
  BigPred = 47,
  IoArrayLen = 108,
  Unknown = 0xFFFFu,
};

struct ExtSym {
  uint32_t symId = 0;
  std::string_view name;
  std::vector<FnParam> params;
  Ty ret;
  uint8_t effects = EFF_NONE;
  MemEffect mem = MemEffect::MemNone;
  bool allocates = false;
  bool isFork = false;
  bool isAllocatorHelper = false;
  bool foldable = false;
  bool writesRc = false;
  bool noReturn = false;
  bool cold = false;
  bool alwaysInline = false;

  bool canHashCons() const {
    return effectsCanEliminate(effects) && mem == MemEffect::MemNone && !allocates &&
           !writesRc && !isFork;
  }
};

const std::vector<ExtSym> &coreExtSyms();
const ExtSym *lookupExtSym(uint32_t symId);
const ExtSym *lookupExtSymByName(std::string_view name);
const ExtSym *resolveExtSym(const ArgPayload &arg);

} // namespace idr

#endif // IDR_UOP_EXTSYM_H
