// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Interprocedural greatest-fixpoint borrow inference preserving FBIP reuse
// candidates for same-sum constructors and zero-RC traversal loops.

#include "Mem/MemoryInternal.h"

#include <algorithm>
#include <vector>

namespace idr::mem {

namespace {

bool hasReusableConForSum(const FnGraph &fg, uint32_t paramSumId, const LayoutTable &layouts) {
  const SumLayoutInfo *pSum = layouts.findSum(paramSumId);
  if (!pSum || pSum->maxCellBytes == 0u) return false;
  for (const UOpNode &nd : fg.nodes) {
    if (nd.op != Op::Con || nd.arg.mask != 0u || (nd.flags & NF_STATIC_CELL) != 0u || nd.arg.a != paramSumId) continue;
    const CtorLayout *c = pSum->findCtor(nd.arg.b);
    if (!c || c->isAtom || c->totalBytes < 8u) continue;
    if (std::any_of(pSum->ctors.begin(), pSum->ctors.end(),
                    [&](const CtorLayout &pc) { return !pc.isAtom && pc.totalBytes == c->totalBytes; })) return true;
  }
  return false;
}

bool isDestructuredInFn(const FnGraph &fg, UOpId valId) {
  return std::any_of(fg.nodes.begin(), fg.nodes.end(), [&](const UOpNode &nd) {
    return (nd.op == Op::Field || nd.op == Op::Tag) && !nd.src.empty() && nd.src[0] == valId;
  });
}

} // namespace

void runBorrowInference(UIRModule &mod, const LayoutTable &layouts, const FnNameMap &fnByName,
                        MemoryStats &stats) {
  const size_t nFns = mod.fns.size();
  std::vector<std::vector<uint8_t>> canBorrow(nFns);
  for (size_t fi = 0u; fi < nFns; ++fi) {
    const FnGraph &fg = mod.fns[fi];
    const RegionNode *root = fg.findRegion(fg.root);
    canBorrow[fi].assign(fg.params.size(), 0u);
    if (!root) continue;
    for (size_t pi = 0u; pi < fg.params.size() && pi < root->params.size(); ++pi) {
      const FnParam &fp = fg.params[pi];
      if (fp.mode != OwnershipMode::Owned || !isTrackedLayoutTy(fp.ty, layouts) || isStrictlyLinearTy(fp.ty)) continue;
      if (fp.ty.tag == TyTag::TSum && isDestructuredInFn(fg, root->params[pi]) &&
          hasReusableConForSum(fg, fp.ty.meta, layouts)) continue;
      canBorrow[fi][pi] = 1u;
    }
  }

  auto paramAllowsBorrow = [&](size_t ci, size_t slot) {
    const FnGraph &callee = mod.fns[ci];
    return slot < callee.params.size() &&
           (callee.params[slot].mode == OwnershipMode::Borrow || canBorrow[ci][slot] != 0u);
  };
  auto isBorrowedInCaller = [&](size_t callerIdx, const FnGraph &caller, const RegionNode *root,
                                UOpId startId) -> bool {
    std::vector<UOpId> work{startId}, seen;
    while (!work.empty()) {
      const UOpId cur = work.back();
      work.pop_back();
      if (containsId(seen, cur)) continue;
      seen.push_back(cur);
      const UOpNode *nd = caller.findNode(cur);
      if (!nd || !isTrackedLayoutTy(nd->ty, layouts) || nd->op == Op::Const) continue;
      if (nd->op == Op::Param && root && nd->home == caller.root && nd->arg.a < caller.params.size()) {
        if (paramAllowsBorrow(callerIdx, nd->arg.a)) continue;
        return false;
      }
      if ((nd->op == Op::Field || nd->op == Op::Guard) && !nd->src.empty()) work.push_back(nd->src[0]);
      else if (nd->op == Op::Where && nd->src.size() >= 3u) { work.push_back(nd->src[1]); work.push_back(nd->src[2]); }
      else return false;
    }
    return true;
  };

  for (bool changed = true; changed;) {
    changed = false;
    // Never mark a callee param Borrow if any TailCall passes an owned value
    // (which would require a post-call drop and demote the tail call).
    for (size_t fi = 0u; fi < nFns; ++fi) {
      const FnGraph &fg = mod.fns[fi];
      const RegionNode *root = fg.findRegion(fg.root);
      for (const UOpNode &nd : fg.nodes) {
        if (nd.op != Op::TailCall) continue;
        auto it = fnByName.find(nd.arg.name);
        if (it == fnByName.end()) continue;
        for (size_t k = 0u, ci = it->second; k < nd.src.size() && k < canBorrow[ci].size(); ++k) {
          if (canBorrow[ci][k] != 0u && !isBorrowedInCaller(fi, fg, root, nd.src[k])) {
            canBorrow[ci][k] = 0u; changed = true;
          }
        }
      }
    }
    for (size_t fi = 0u; fi < nFns; ++fi) {
      const FnGraph &fg = mod.fns[fi];
      const RegionNode *root = fg.findRegion(fg.root);
      if (!root) continue;
      for (size_t pi = 0u; pi < fg.params.size() && pi < root->params.size(); ++pi) {
        if (canBorrow[fi][pi] == 0u) continue;
        const UOpId pId = root->params[pi];
        const bool destructured = isDestructuredInFn(fg, pId);
        auto useOk = [&](const UOpNode &nd) {
          auto allSlots = [&](auto slotOk) {
            for (size_t k = 0u; k < nd.src.size(); ++k) if (nd.src[k] == pId && !slotOk(k)) return false;
            return true;
          };
          switch (nd.op) {
          case Op::Field: case Op::Tag: case Op::Load: case Op::ArrayIndex:
          case Op::ArrayView: case Op::StrConcat: case Op::IsUnique: case Op::Guard: return true;
          case Op::Return: return destructured;
          case Op::StrWrite: return nd.src.empty() || nd.src[0] != pId;
          case Op::MemoForce: return static_cast<MemoMode>(nd.arg.sub) == MemoMode::Shared;
          case Op::ExtCall: {
            const ExtSym *sym = resolveExtSym(nd.arg);
            return sym && allSlots([&](size_t k) { return k < sym->params.size() && sym->params[k].mode == OwnershipMode::Borrow; });
          }
          case Op::Call: case Op::TailCall: {
            auto it = fnByName.find(nd.arg.name);
            return it != fnByName.end() && allSlots([&](size_t k) { return paramAllowsBorrow(it->second, k); });
          }
          case Op::Jump: case Op::Loop: {
            const RegionNode *trn = fg.findRegion(nd.arg.b);
            return trn && allSlots([&](size_t k) {
              const UOpNode *tp = k < trn->params.size() ? fg.findNode(trn->params[k]) : nullptr;
              return tp && static_cast<OwnershipMode>(tp->arg.sub) == OwnershipMode::Borrow;
            });
          }
          default: return false;
          }
        };
        if (std::any_of(fg.nodes.begin(), fg.nodes.end(),
                        [&](const UOpNode &nd) { return containsId(nd.src, pId) && !useOk(nd); })) {
          canBorrow[fi][pi] = 0u; changed = true;
        }
      }
    }
  }

  for (size_t fi = 0u; fi < nFns; ++fi) {
    FnGraph &fg = mod.fns[fi];
    const RegionNode *root = fg.findRegion(fg.root);
    if (!root) continue;
    for (size_t pi = 0u; pi < fg.params.size() && pi < root->params.size(); ++pi) {
      if (canBorrow[fi][pi] == 0u) continue;
      fg.params[pi].mode = OwnershipMode::Borrow;
      if (UOpNode *pn = fg.findNode(root->params[pi])) {
        pn->arg = ArgPayload::makeParamSlot(static_cast<uint32_t>(pi), OwnershipMode::Borrow);
      }
      ++stats.borrowParams;
    }
  }
}

} // namespace idr::mem
