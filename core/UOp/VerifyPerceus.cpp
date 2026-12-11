// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Post-memory Perceus linear ownership and hole-protocol verifier.

#include "UOp/Codec.h"
#include "UOp/Internal.h"

#include <algorithm>
#include <sstream>
#include <utility>

namespace idr {

std::optional<std::string> verifyPerceus(const FnGraph &fg, const UIRModule *mod) {
  struct OwnState {
    std::vector<std::pair<UOpId, uint32_t>> owned;
    std::vector<UOpId> borrowed, filledH;
    void addOwn(UOpId u) { for (auto &[k, n] : owned) if (k == u) { ++n; return; } owned.push_back({u, 1}); }
    bool has(const std::vector<UOpId> &v, UOpId u) const { return std::find(v.begin(), v.end(), u) != v.end(); }
    bool decOwn(UOpId u) {
      for (size_t i = 0; i < owned.size(); ++i) {
        if (owned[i].first != u) continue;
        if (owned[i].second == 0) return false;
        if (--owned[i].second == 0) owned.erase(owned.begin() + static_cast<std::ptrdiff_t>(i));
        return true;
      }
      return false;
    }
  };
  auto trackedTy = [](const Ty &t) { return isManagedTy(t) || detail::isStrictlyLinearTy(t); };
  auto consumeOwn = [&](UOpId u, OwnState &st) -> std::optional<std::string> {
    const UOpNode *nd = fg.findNode(u);
    if (!nd || nd->op == Op::Const || !trackedTy(nd->ty) || st.decOwn(u)) return std::nullopt;
    return (st.has(st.borrowed, u) ? "cannot consume borrowed v" : "use of already-consumed owned/linear v") + std::to_string(u);
  };
  auto consumeAll = [&](std::span<const UOpId> us, OwnState &st) -> std::optional<std::string> {
    for (UOpId u : us) if (auto e = consumeOwn(u, st)) return e;
    return std::nullopt;
  };
  auto consumeModes = [&](std::span<const UOpId> us, std::span<const FnParam> ps, OwnState &st) -> std::optional<std::string> {
    for (size_t i = 0, n = std::min(us.size(), ps.size()); i < n; ++i)
      if (ps[i].mode != OwnershipMode::Borrow) if (auto e = consumeOwn(us[i], st)) return e;
    return std::nullopt;
  };
  auto consumeCall = [&](const UOpNode &nd, OwnState &st) -> std::optional<std::string> {
    if (nd.arg.tag == ArgTag::Call)
      if (const FnGraph *cal = (nd.arg.name == fg.fnName) ? &fg : (mod ? mod->findFn(nd.arg.name) : nullptr))
        return consumeModes(nd.src, cal->params, st);
    return consumeAll(nd.src, st);
  };
  auto leakErr = [](const OwnState &st, RegionId rid) -> std::optional<std::string> {
    if (st.owned.empty()) return std::nullopt;
    std::ostringstream os; os << "leaked owned values [";
    for (size_t i = 0; i < st.owned.size(); ++i) os << (i > 0 ? ", v" : "v") << st.owned[i].first;
    os << "] at terminator of r" << rid;
    return os.str();
  };

  struct Work { RegionId rgn; OwnState st; uint32_t budget; };
  for (std::vector<Work> work{{fg.root, {}, static_cast<uint32_t>(fg.regions.size() + 1)}}; !work.empty();) {
    Work cur = std::move(work.back()); work.pop_back();
    const RegionNode *rn = cur.budget > 0 ? fg.findRegion(cur.rgn) : nullptr;
    if (!rn) continue;
    OwnState &st = cur.st;
    const uint32_t nextB = cur.budget - 1;
    for (UOpId p : rn->params) {
      const UOpNode *pn = fg.findNode(p);
      if (!pn || pn->arg.tag != ArgTag::ParamSlot) continue;
      if (static_cast<OwnershipMode>(pn->arg.sub) == OwnershipMode::Borrow) st.borrowed.push_back(p);
      else if (trackedTy(pn->ty)) st.addOwn(p);
    }
    for (UOpId uid : rn->stmts) {
      const UOpNode *nd = fg.findNode(uid);
      if (!nd) continue;
      switch (nd->op) {
      case Op::Dup:
        if (nd->src.size() == 1) if (const UOpNode *v = fg.findNode(nd->src[0])) {
          if (detail::isStrictlyLinearTy(v->ty)) return "cannot DUP strictly linear capability v" + std::to_string(nd->src[0]);
          if (isManagedTy(v->ty)) st.addOwn(nd->src[0]);
        }
        break;
      case Op::Drop: if (nd->src.size() == 1) if (auto e = consumeOwn(nd->src[0], st)) return e; break;
      case Op::Reset: case Op::StrWrite:
        if (nd->op == Op::Reset ? nd->src.size() == 1 : !nd->src.empty()) {
          if (auto e = consumeOwn(nd->src[0], st)) return e;
          st.addOwn(uid);
        }
        break;
      case Op::Reuse: if (nd->src.empty()) break; [[fallthrough]];
      case Op::Con: if (auto e = consumeAll(nd->src, st)) return e; st.addOwn(uid); break;
      case Op::Hole:
        if (nd->arg.tag != ArgTag::Hole) break;
        switch (static_cast<HoleKind>(nd->arg.sub)) {
        case HoleKind::Root: case HoleKind::Field: st.addOwn(uid); break;
        case HoleKind::Fill:
          if (nd->src.size() == 2) {
            if (st.has(st.filledH, nd->src[0])) return "double hole.fill on v" + std::to_string(nd->src[0]);
            if (auto e = consumeAll(nd->src, st)) return e;
            st.filledH.push_back(nd->src[0]);
          }
          break;
        case HoleKind::Take:
          if (nd->src.size() == 1) {
            if (!st.has(st.filledH, nd->src[0])) return "hole.take before hole.fill on v" + std::to_string(nd->src[0]);
            if (isManagedTy(nd->ty)) st.addOwn(uid);
          }
          break;
        }
        break;
      case Op::Alloc: if (isManagedTy(nd->ty)) st.addOwn(uid); break;
      case Op::ArrayBuild: case Op::StrConcat: st.addOwn(uid); break;
      case Op::ArrayUpdate: if (nd->arg.tag == ArgTag::ArrayUpdate) work.push_back({nd->arg.b, {}, nextB}); break;
      case Op::MemoDelay:
        if (auto e = consumeAll(nd->src, st)) return e;
        if (nd->arg.tag == ArgTag::MemoDelay) work.push_back({nd->arg.b, {}, nextB});
        st.addOwn(uid);
        break;
      case Op::MemoForce:
        if (nd->arg.tag == ArgTag::MemoForce && static_cast<MemoMode>(nd->arg.sub) == MemoMode::Consume && nd->src.size() == 1)
          if (auto e = consumeOwn(nd->src[0], st)) return e;
        if (isManagedTy(nd->ty)) st.addOwn(uid);
        break;
      case Op::Exchange:
        if (nd->src.size() == 2 || nd->src.size() == 3) {
          if (auto e = consumeOwn(nd->src.back(), st)) return e;
          if (isManagedTy(nd->ty)) st.addOwn(uid);
        }
        break;
      case Op::ExtCall:
        if (const ExtSym *sym = (nd->arg.tag == ArgTag::ExtSym) ? resolveExtSym(nd->arg) : nullptr) {
          if (auto e = consumeModes(nd->src, sym->params, st)) return e;
          if (trackedTy(nd->ty)) st.addOwn(uid);
        }
        break;
      case Op::Call:
        if (nd->arg.tag == ArgTag::Call) { if (auto e = consumeCall(*nd, st)) return e; if (trackedTy(nd->ty)) st.addOwn(uid); }
        break;
      default: break;
      }
    }
    const UOpNode *tn = fg.findNode(rn->term);
    if (!tn) continue;
    switch (tn->op) {
    case Op::Return:
      if (tn->src.size() == 1) if (auto e = consumeOwn(tn->src[0], st)) return e;
      if (auto e = leakErr(st, rn->rgnId)) return e;
      break;
    case Op::TailCall:
      if (auto e = consumeCall(*tn, st)) return e;
      if (auto e = leakErr(st, rn->rgnId)) return e;
      break;
    case Op::Switch:
      if (tn->arg.tag == ArgTag::Switch) {
        work.push_back({tn->arg.b, st, nextB});
        for (const auto &arm : tn->arg.switchArms) work.push_back({arm.target, st, nextB});
      }
      break;
    case Op::Wait:
      if (tn->arg.tag == ArgTag::Wait) { work.push_back({tn->arg.c, st, nextB}); work.push_back({tn->arg.b, st, nextB}); }
      break;
    case Op::Jump:
      if (tn->arg.tag == ArgTag::Jump)
        if (const RegionNode *trn = fg.findRegion(tn->arg.b); trn && trn->kind == RegionKind::Join) {
          for (size_t i = 0, n = std::min(tn->src.size(), trn->params.size()); i < n; ++i) {
            const UOpNode *pn = fg.findNode(trn->params[i]);
            if (!(pn && pn->arg.tag == ArgTag::ParamSlot && static_cast<OwnershipMode>(pn->arg.sub) == OwnershipMode::Borrow))
              if (auto e = consumeOwn(tn->src[i], st)) return e;
          }
          work.push_back({tn->arg.b, std::move(st), nextB});
        }
      break;
    default: break;
    }
  }
  return std::nullopt;
}

} // namespace idr
