// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative structural, dominance, phase, and region verifier for FnGraph and UIRModule.

#include "UOp/Codec.h"
#include "UOp/Internal.h"

#include <unordered_map>
#include <utility>

namespace idr {

namespace {

template <class Vec, class Id, class MemPtr>
std::optional<std::string> indexUniqueIds(const Vec &vec, MemPtr field, const char *dupPfx,
                                          std::unordered_map<Id, size_t> &out) {
  out.reserve(vec.size());
  for (size_t i = 0; i < vec.size(); ++i) {
    if (!out.emplace(vec[i].*field, i).second) return dupPfx + std::to_string(vec[i].*field);
  }
  return std::nullopt;
}

} // namespace

std::optional<std::string> verifyFn(const FnGraph &fg, Phase ph, const UIRModule *mod) {
  std::unordered_map<UOpId, size_t> nodeIdx;
  if (auto e = indexUniqueIds(fg.nodes, &UOpNode::nodeId, "duplicate node id v", nodeIdx)) return e;
  std::unordered_map<RegionId, size_t> rgnIdx;
  if (auto e = indexUniqueIds(fg.regions, &RegionNode::rgnId, "duplicate region id r", rgnIdx)) return e;

  auto findPos = [](const auto &idx, uint32_t id, const char *pfx) -> Result<size_t> {
    if (auto it = idx.find(id); it != idx.end()) return it->second;
    return std::unexpected(pfx + std::to_string(id));
  };
  auto findNode = [&](UOpId id) { return findPos(nodeIdx, id, "missing node v"); };
  auto findRgn = [&](RegionId id) { return findPos(rgnIdx, id, "missing region r"); };

  auto rootPosRes = findRgn(fg.root);
  if (!rootPosRes) return rootPosRes.error();
  const size_t rootPos = *rootPosRes;
  if (fg.regions[rootPos].parent.has_value() || fg.regions[rootPos].kind != RegionKind::FnBody)
    return "invalid root region r" + std::to_string(fg.root);

  const size_t nRgns = fg.regions.size();
  std::vector<std::vector<size_t>> children(nRgns);
  std::vector<uint8_t> rgnState(nRgns, 0);
  rgnState[rootPos] = 2;
  for (size_t i = 0; i < nRgns; ++i) {
    if (rgnState[i] == 2) continue;
    std::vector<size_t> trail;
    for (size_t cur = i; rgnState[cur] == 0;) {
      rgnState[cur] = 1; trail.push_back(cur);
      const auto &rn = fg.regions[cur];
      if (!rn.parent) return "region r" + std::to_string(rn.rgnId) + " does not reach root";
      auto pPos = findRgn(*rn.parent);
      if (!pPos) return pPos.error();
      cur = *pPos;
      if (rgnState[cur] == 1) return "cyclic region parent tree at r" + std::to_string(fg.regions[cur].rgnId);
    }
    for (size_t t : trail) rgnState[t] = 2;
  }
  for (size_t i = 0; i < nRgns; ++i) if (fg.regions[i].parent) children[rgnIdx.at(*fg.regions[i].parent)].push_back(i);

  auto isValueSubRgn = [](RegionKind rk) {
    return rk == RegionKind::Lambda || rk == RegionKind::Memo || rk == RegionKind::ArrayBody ||
           rk == RegionKind::RangeBody || rk == RegionKind::ReduceBody || rk == RegionKind::UpdateBody;
  };
  std::vector<uint32_t> tin(nRgns, 0), tout(nRgns, 0);
  std::vector<uint8_t> isFnRet(nRgns, 0);
  uint32_t timer = 1; tin[rootPos] = 1; isFnRet[rootPos] = 1;
  for (std::vector<std::pair<size_t, size_t>> euler{{rootPos, 0}}; !euler.empty();) {
    if (auto &[u, ci] = euler.back(); ci < children[u].size()) {
      const size_t ch = children[u][ci++]; tin[ch] = ++timer;
      isFnRet[ch] = (isFnRet[u] && !isValueSubRgn(fg.regions[ch].kind)) ? 1u : 0u;
      euler.push_back({ch, 0});
    } else { tout[u] = timer; euler.pop_back(); }
  }
  auto dominatesPos = [&](size_t anc, size_t cur) { return tin[anc] <= tin[cur] && tout[cur] <= tout[anc]; };

  std::unordered_map<UOpId, std::pair<RegionId, size_t>> stmtLoc;
  for (const auto &rn : fg.regions)
    for (size_t pos = 0; pos < rn.stmts.size(); ++pos)
      if (!stmtLoc.emplace(rn.stmts[pos], std::pair<RegionId, size_t>{rn.rgnId, pos}).second)
        return "duplicate statement v" + std::to_string(rn.stmts[pos]);

  std::vector<uint8_t> pureColor(fg.nodes.size(), 0);
  for (size_t i = 0; i < fg.nodes.size(); ++i) {
    if (pureColor[i] != 0 || opRole(fg.nodes[i].op) != OpRole::RolePure) continue;
    pureColor[i] = 1;
    for (std::vector<std::pair<size_t, size_t>> dfs{{i, 0}}; !dfs.empty();) {
      if (auto &[u, si] = dfs.back(); si < fg.nodes[u].src.size()) {
        const UOpId sid = fg.nodes[u].src[si++];
        auto sp = findNode(sid);
        if (!sp) return sp.error();
        if (opRole(fg.nodes[*sp].op) != OpRole::RolePure) continue;
        if (pureColor[*sp] == 1) return "cyclic pure DAG through v" + std::to_string(sid);
        if (pureColor[*sp] == 0) { pureColor[*sp] = 1; dfs.push_back({*sp, 0}); }
      } else { pureColor[u] = 2; dfs.pop_back(); }
    }
  }

  auto collectSrcTys = [&](std::span<const UOpId> srcs, std::vector<Ty> &out) -> std::optional<std::string> {
    out.clear();
    for (UOpId s : srcs) {
      auto sp = findNode(s);
      if (!sp) return sp.error();
      out.push_back(fg.nodes[*sp].ty);
    }
    return std::nullopt;
  };

  std::vector<Ty> tys;
  for (const auto &nd : fg.nodes) {
    if (!allowedInPhase(ph, nd.op)) return "op " + std::string(opName(nd.op)) + " forbidden in phase at v" + std::to_string(nd.nodeId);
    const ExtSym *extSym = (nd.op == Op::ExtCall && nd.arg.tag == ArgTag::ExtSym) ? resolveExtSym(nd.arg) : nullptr;
    if (opRole(nd.op) == OpRole::RoleStmt && !(extSym && extSym->canHashCons()) && !stmtLoc.contains(nd.nodeId))
      return "floating non-pure op " + std::string(opName(nd.op)) + " outside stmts at v" + std::to_string(nd.nodeId);
    if (nd.arg.tag == ArgTag::Unreachable && !nd.arg.flag) return "untrusted unreachable at v" + std::to_string(nd.nodeId);
    auto hPos = findRgn(nd.home);
    if (!hPos) return hPos.error();
    const RegionNode &homeRn = fg.regions[*hPos];
    tys.clear();
    for (UOpId s : nd.src) {
      auto sp = findNode(s);
      if (!sp) return sp.error();
      const UOpNode &sn = fg.nodes[*sp];
      if (detail::isIsolatedRegionKind(homeRn.kind) && sn.home != nd.home)
        return "isolated region r" + std::to_string(nd.home) + " references outer v" + std::to_string(s);
      auto snHome = findRgn(sn.home);
      if (!snHome) return snHome.error();
      if (!dominatesPos(*snHome, *hPos))
        return "v" + std::to_string(s) + " in r" + std::to_string(sn.home) + " does not dominate r" + std::to_string(nd.home);
      tys.push_back(sn.ty);
    }
    if (static_cast<uint8_t>(nd.op) >= kNumOps || nd.arg.tag != opExpectedArg(nd.op))
      return "type error at v" + std::to_string(nd.nodeId) + ": mismatched arg payload for " + std::string(opName(nd.op));
    if (auto err = detail::verifyNodeTyping(fg, mod, nd, tys, extSym, rgnIdx)) return err;
  }

  std::vector<Ty> argTys, parTys;
  for (size_t rPos = 0; rPos < nRgns; ++rPos) {
    const RegionNode &rn = fg.regions[rPos];
    for (size_t idx = 0; idx < rn.params.size(); ++idx) {
      auto pp = findNode(rn.params[idx]);
      if (!pp) return pp.error();
      const UOpNode &pn = fg.nodes[*pp];
      if (pn.op != Op::Param || pn.home != rn.rgnId || pn.arg.tag != ArgTag::ParamSlot || pn.arg.a != idx)
        return "param v" + std::to_string(rn.params[idx]) + " owned by r" + std::to_string(pn.home) + " listed in r" + std::to_string(rn.rgnId);
    }
    for (size_t pos = 0; pos < rn.stmts.size(); ++pos) {
      const UOpId u = rn.stmts[pos];
      auto up = findNode(u);
      if (!up) return up.error();
      const UOpNode &nd = fg.nodes[*up];
      if (opRole(nd.op) == OpRole::RoleTerm) return "terminator " + std::string(opName(nd.op)) + " inside stmts at v" + std::to_string(u);
      for (UOpId s : nd.src) {
        auto sp = findNode(s);
        if (!sp) return sp.error();
        if (fg.nodes[*sp].home != rn.rgnId) continue;
        if (auto sl = stmtLoc.find(s); sl != stmtLoc.end() && sl->second.first == rn.rgnId && sl->second.second >= pos)
          return "v" + std::to_string(u) + " uses later stmt v" + std::to_string(s) + " in r" + std::to_string(rn.rgnId);
      }
    }
    auto tp = findNode(rn.term);
    if (!tp) return tp.error();
    const UOpNode &tn = fg.nodes[*tp];
    if (opRole(tn.op) != OpRole::RoleTerm) return "non-terminator " + std::string(opName(tn.op)) + " as term at v" + std::to_string(rn.term);
    if (tn.op == Op::Jump && tn.arg.tag == ArgTag::Jump) {
      auto toP = findRgn(tn.arg.b);
      if (!toP) return toP.error();
      const RegionNode &tgt = fg.regions[*toP];
      if (tgt.kind == RegionKind::Join) {
        if (dominatesPos(*toP, rPos)) return "cyclic jump from r" + std::to_string(rn.rgnId) + " to join r" + std::to_string(tn.arg.b);
      } else if (tgt.kind != RegionKind::Loop || (!dominatesPos(*toP, rPos) && tgt.parent != rn.rgnId))
        return "invalid jump from r" + std::to_string(rn.rgnId) + " to r" + std::to_string(tn.arg.b);
      if (auto e = collectSrcTys(tn.src, argTys)) return e;
      if (auto e = collectSrcTys(tgt.params, parTys)) return e;
      if (argTys != parTys) return "jump args mismatch from r" + std::to_string(rn.rgnId) + " to r" + std::to_string(tn.arg.b);
    }
    if (isFnRet[rPos] && tn.op == Op::Return && tn.src.size() == 1) {
      auto rp = findNode(tn.src[0]);
      if (!rp) return rp.error();
      if (fg.nodes[*rp].ty != fg.retTy) return "type error at v" + std::to_string(tn.nodeId) + ": return type != fn retTy";
    }
  }
  return std::nullopt;
}

std::optional<std::string> verifyModule(const UIRModule &mod, Phase ph) {
  std::unordered_map<uint32_t, bool> seenSums;
  for (const auto &sd : mod.sums) if (!seenSums.emplace(sd.sumId, true).second) return "duplicate sum id sum#" + std::to_string(sd.sumId);
  std::unordered_map<std::string_view, bool> seenFns;
  for (const auto &fg : mod.fns) {
    if (!seenFns.emplace(fg.fnName, true).second) return "duplicate function @" + fg.fnName;
    if (auto err = verifyFn(fg, ph, &mod)) return "@" + fg.fnName + ": " + *err;
  }
  return std::nullopt;
}

} // namespace idr
