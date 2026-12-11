// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Shared graph, region-tree, integer-width, and compaction primitives used across Opt/ and Mem/.
#ifndef IDR_OPT_GRAPH_UTIL_H
#define IDR_OPT_GRAPH_UTIL_H

#include "UOp.h"

#include <algorithm>
#include <limits>
#include <unordered_map>

namespace idr::gu {

constexpr uint32_t alignUp(uint32_t v, uint32_t a) { return (a <= 1u || v % a == 0u) ? v : (v + (a - (v % a))); }
constexpr uint64_t widthMask(Width w) { return w == Width::W8 ? 0xFFu : w == Width::W16 ? 0xFFFFu : w == Width::W32 ? 0xFFFFFFFFu : ~uint64_t{0}; }
constexpr int64_t widthMinSigned(Width w) { return w == Width::W8 ? -128 : w == Width::W16 ? -32768 : w == Width::W32 ? -2147483648LL : std::numeric_limits<int64_t>::min(); }
constexpr int64_t widthMaxSigned(Width w) { return w == Width::W8 ? 127 : w == Width::W16 ? 32767 : w == Width::W32 ? 2147483647LL : std::numeric_limits<int64_t>::max(); }
constexpr uint64_t maskBits(Width w, uint64_t x) { return x & widthMask(w); }
constexpr int64_t toSigned(Width w, uint64_t raw) {
  const uint64_t u = maskBits(w, raw);
  return w == Width::W8 ? static_cast<int8_t>(u) : w == Width::W16 ? static_cast<int16_t>(u) : w == Width::W32 ? static_cast<int32_t>(u) : static_cast<int64_t>(u);
}
constexpr bool isIsolatedRegionKind(RegionKind rk) { return rk == RegionKind::Lambda || rk == RegionKind::Memo || rk == RegionKind::UpdateBody; }
constexpr bool isValueSubRegion(RegionKind rk) {
  return isIsolatedRegionKind(rk) || rk == RegionKind::ArrayBody || rk == RegionKind::RangeBody || rk == RegionKind::ReduceBody;
}

inline bool containsId(std::span<const UOpId> v, UOpId id) { return std::find(v.begin(), v.end(), id) != v.end(); }
inline uint32_t maxNodeId(const FnGraph &fg) { uint32_t m = 0u; for (const auto &n : fg.nodes) m = std::max(m, n.nodeId); return m; }
inline uint32_t maxRegionId(const FnGraph &fg) { uint32_t m = 0u; for (const auto &r : fg.regions) m = std::max(m, r.rgnId); return m; }
inline std::optional<size_t> findStmtIndex(const RegionNode &rn, UOpId id) {
  for (size_t i = 0u; i < rn.stmts.size(); ++i) if (rn.stmts[i] == id) return i;
  return std::nullopt;
}
inline bool isCallNode(const UOpNode &nd) { return (nd.op == Op::Call || nd.op == Op::TailCall) && nd.arg.tag == ArgTag::Call; }
inline bool isNamedCall(const UOpNode &nd, Op op, std::string_view name) { return nd.op == op && nd.arg.tag == ArgTag::Call && nd.arg.name == name; }
inline UOpId pushNodeWithId(FnGraph &fg, UOpId id, Op op, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg, uint16_t flags) {
  fg.nodes.push_back(UOpNode{id, op, flags, std::move(ty), home, std::move(src), std::move(arg)}); return id;
}
inline UOpId addDenseNode(FnGraph &fg, Op op, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg, uint16_t flags = NF_NONE) {
  return pushNodeWithId(fg, static_cast<UOpId>(fg.nodes.size()), op, std::move(ty), home, std::move(src), std::move(arg), flags);
}
inline UOpId appendFreshNode(FnGraph &fg, Op op, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg, uint16_t flags = NF_NONE) {
  return pushNodeWithId(fg, fg.nodes.empty() ? 0u : (maxNodeId(fg) + 1u), op, std::move(ty), home, std::move(src), std::move(arg), flags);
}
inline void replaceAllUses(FnGraph &fg, UOpId from, UOpId to) { for (UOpNode &nd : fg.nodes) for (UOpId &s : nd.src) if (s == from) s = to; }
inline std::vector<uint32_t> countUses(const FnGraph &fg) {
  std::vector<uint32_t> uc(fg.nodes.empty() ? 0u : (maxNodeId(fg) + 1u), 0u);
  for (const UOpNode &nd : fg.nodes) for (UOpId s : nd.src) if (s < uc.size()) ++uc[s];
  return uc;
}

template <class Idx = size_t>
std::unordered_map<std::string_view, Idx> buildFnNameMap(const UIRModule &mod) {
  std::unordered_map<std::string_view, Idx> m; m.reserve(mod.fns.size());
  for (size_t i = 0u; i < mod.fns.size(); ++i) m.emplace(mod.fns[i].fnName, static_cast<Idx>(i));
  return m;
}

template <class Arg, class F>
void forEachArgRegion(Arg &arg, F &&fn, bool includeJump = true) {
  switch (arg.tag) {
  case ArgTag::Jump: if (includeJump) fn(arg.b); break;
  case ArgTag::Region: case ArgTag::Lambda: case ArgTag::MemoDelay:
  case ArgTag::ArrayBuild: case ArgTag::Range: case ArgTag::Reduce: case ArgTag::ArrayUpdate: fn(arg.b); break;
  case ArgTag::Wait: fn(arg.b); fn(arg.c); break;
  case ArgTag::Switch: for (auto &arm : arg.switchArms) fn(arm.target); fn(arg.b); break;
  default: break;
  }
}
inline void remapArgRegions(ArgPayload &arg, std::span<const RegionId> rgnMap) {
  forEachArgRegion(arg, [&](RegionId &r) { if (r < rgnMap.size() && rgnMap[r] != kNoRegion) r = rgnMap[r]; });
}
inline void collectChildRegions(const UOpNode &nd, std::vector<RegionId> &out) {
  forEachArgRegion(nd.arg, [&](RegionId r) { out.push_back(r); }, false);
}
template <class F>
bool anyRegionAnc(const FnGraph &fg, RegionId cur, bool stopIsolated, F &&pred) {
  for (size_t s = 0u, lim = fg.regions.size() + 1u; s < lim; ++s) {
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn) return false;
    if (pred(*rn)) return true;
    if (!rn->parent || (stopIsolated && isIsolatedRegionKind(rn->kind))) return false;
    cur = *rn->parent;
  }
  return false;
}
inline bool isDescendantOf(const FnGraph &fg, RegionId r, RegionId anc) {
  return anyRegionAnc(fg, r, false, [&](const RegionNode &rn) { return rn.rgnId == anc; });
}
inline bool isFnReturningRegion(const FnGraph &fg, RegionId cur) {
  bool blocked = false;
  return anyRegionAnc(fg, cur, false, [&](const RegionNode &rn) {
    if (isValueSubRegion(rn.kind)) { blocked = true; return true; }
    return rn.rgnId == fg.root;
  }) && !blocked;
}
inline RegionId switchArmFor(const UOpNode &sw, int64_t key) {
  for (const SwitchArm &a : sw.arg.switchArms) if (a.key.fitsInt64() && a.key.toInt64() == key) return a.target;
  return sw.arg.b;
}

inline std::vector<RegionId> collectSubtreeRegions(const FnGraph &fg, RegionId entryR, bool stopIsolated = false) {
  const uint32_t rCap = fg.regions.empty() ? 0u : (maxRegionId(fg) + 1u);
  if (entryR >= rCap) return {};
  std::vector<RegionId> out{entryR}; std::vector<uint8_t> seen(rCap, 0u); seen[entryR] = 1u;
  for (size_t qi = 0u; qi < out.size(); ++qi)
    for (const RegionNode &rn : fg.regions)
      if (rn.parent == out[qi] && !seen[rn.rgnId] && (!stopIsolated || !isIsolatedRegionKind(rn.kind))) { seen[rn.rgnId] = 1u; out.push_back(rn.rgnId); }
  return out;
}

inline std::vector<RegionId> collectReachableRegions(const FnGraph &fg, std::vector<uint8_t> &reach) {
  reach.assign(fg.regions.size(), 0u);
  if (fg.root >= fg.regions.size()) return {};
  std::vector<RegionId> q{fg.root}, cbuf; reach[fg.root] = 1u;
  for (size_t qi = 0u; qi < q.size(); ++qi) {
    const auto &rn = fg.regions[q[qi]]; cbuf.clear();
    for (UOpId s : rn.stmts) if (s < fg.nodes.size()) collectChildRegions(fg.nodes[s], cbuf);
    if (rn.term < fg.nodes.size()) collectChildRegions(fg.nodes[rn.term], cbuf);
    for (RegionId cr : cbuf) if (cr < reach.size() && !reach[cr]) { reach[cr] = 1u; q.push_back(cr); }
  }
  return q;
}

template <class KeepNode, class KeepRgn>
void compactFnGraphPred(FnGraph &fg, KeepNode &&keepNode, KeepRgn &&keepRgn, bool rootFirst = false, bool filterStmts = false) {
  const uint32_t rCap = fg.regions.empty() ? 0u : (maxRegionId(fg) + 1u);
  const uint32_t nCap = fg.nodes.empty() ? 0u : (maxNodeId(fg) + 1u);
  std::vector<RegionId> rMap(rCap, kNoRegion); std::vector<RegionNode> newRgns; newRgns.reserve(fg.regions.size());
  auto pushR = [&](RegionNode &rn) {
    if (!keepRgn(rn.rgnId)) return;
    const auto nid = static_cast<RegionId>(newRgns.size());
    rMap[rn.rgnId] = nid; newRgns.push_back(std::move(rn)); newRgns.back().rgnId = nid;
  };
  if (rootFirst) {
    if (RegionNode *rr = fg.findRegion(fg.root)) pushR(*rr);
    for (RegionNode &rn : fg.regions) if (rn.rgnId != fg.root && rMap[rn.rgnId] == kNoRegion) pushR(rn);
  } else for (RegionNode &rn : fg.regions) pushR(rn);

  std::vector<UOpId> nMap(nCap, kNoUOp); std::vector<UOpNode> newNodes; newNodes.reserve(fg.nodes.size());
  for (UOpNode &nd : fg.nodes) {
    if (!keepNode(nd.nodeId)) continue;
    const auto nid = static_cast<UOpId>(newNodes.size());
    nMap[nd.nodeId] = nid; newNodes.push_back(std::move(nd)); newNodes.back().nodeId = nid;
  }
  for (UOpNode &nd : newNodes) { nd.home = rMap[nd.home]; for (UOpId &s : nd.src) s = nMap[s]; remapArgRegions(nd.arg, rMap); }
  for (RegionNode &rn : newRgns) {
    if (rn.parent) rn.parent = rMap[*rn.parent];
    for (UOpId &p : rn.params) p = nMap[p];
    if (filterStmts) {
      std::vector<UOpId> kept; kept.reserve(rn.stmts.size());
      for (UOpId s : rn.stmts) if (s < nMap.size() && nMap[s] != kNoUOp) kept.push_back(nMap[s]);
      rn.stmts = std::move(kept);
    } else for (UOpId &s : rn.stmts) s = nMap[s];
    if (rn.term != kNoUOp) rn.term = nMap[rn.term];
  }
  if (fg.root < rMap.size()) fg.root = rMap[fg.root];
  fg.nodes = std::move(newNodes); fg.regions = std::move(newRgns);
}

} // namespace idr::gu

#endif // IDR_OPT_GRAPH_UTIL_H
