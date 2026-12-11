// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Reachability, bottom-up region side-effect summary, effect-gated dead code
// elimination, and dense ID compaction for FnGraph.

#include "Opt/RewriteInternal.h"

namespace idr::rw {

uint32_t dceAndCompactFn(FnGraph &fg, const UIRModule *mod, const std::unordered_set<std::string_view> *pureCallees,
                         const ModuleProps *mp, const std::unordered_map<std::string_view, uint8_t> *effMap) {
  std::vector<uint8_t> rgnReach(fg.regions.size(), 0);
  std::vector<RegionId> rQueue{fg.root}, childBuf; rgnReach[fg.root] = 1;
  for (size_t qi = 0; qi < rQueue.size(); ++qi) {
    const auto &rn = fg.regions[rQueue[qi]]; childBuf.clear();
    for (UOpId s : rn.stmts) if (s < fg.nodes.size()) collectChildRegions(fg.nodes[s], childBuf);
    if (rn.term < fg.nodes.size()) collectChildRegions(fg.nodes[rn.term], childBuf);
    for (RegionId cr : childBuf) if (cr < rgnReach.size() && !rgnReach[cr]) { rgnReach[cr] = 1; rQueue.push_back(cr); }
  }

  FnProps localProps = (mod && mp && effMap) ? analyzeFnWithProps(fg, *mod, *mp, *effMap) : analyzeFn(fg, mod);
  auto stmtLocallyEff = [&](UOpId id) -> bool {
    const auto &nd = fg.nodes[id];
    if (!effectsCanEliminate(id < localProps.nodes.size() ? localProps.nodes[id].effects : 0x1Fu)) return true;
    if (nd.op == Op::Call) return !(nd.arg.tag == ArgTag::Call && pureCallees && pureCallees->contains(nd.arg.name));
    if (nd.op == Op::ExtCall) { const ExtSym *sym = nd.arg.tag == ArgTag::ExtSym ? resolveExtSym(nd.arg) : nullptr; return !(sym && sym->canHashCons()); }
    return opWritesMemory(nd.op) || nd.op == Op::Barrier || nd.op == Op::Join || nd.op == Op::Loop || nd.op == Op::Range;
  };

  std::vector<uint8_t> rgnEff(fg.regions.size(), 0);
  for (size_t qi = rQueue.size(); qi > 0; --qi) {
    const RegionId r = rQueue[qi - 1]; const auto &rn = fg.regions[r]; bool eff = false;
    for (UOpId s : rn.stmts) {
      if (s >= fg.nodes.size()) continue;
      if (stmtLocallyEff(s)) { eff = true; break; }
      childBuf.clear(); collectChildRegions(fg.nodes[s], childBuf);
      for (RegionId cr : childBuf) if (cr < rgnEff.size() && rgnEff[cr]) eff = true;
      if (eff) break;
    }
    if (!eff && rn.term < fg.nodes.size()) {
      if (!effectsCanEliminate(rn.term < localProps.nodes.size() ? localProps.nodes[rn.term].effects : 0u)) eff = true;
      childBuf.clear(); collectChildRegions(fg.nodes[rn.term], childBuf);
      for (RegionId cr : childBuf) if (cr < rgnEff.size() && rgnEff[cr]) eff = true;
    }
    rgnEff[r] = eff ? 1u : 0u;
  }

  std::vector<uint8_t> live(fg.nodes.size(), 0), rgnLive(fg.regions.size(), 0);
  std::vector<UOpId> liveQ; std::vector<RegionId> rLiveQ{fg.root}; rgnLive[fg.root] = 1;
  auto markLive = [&](UOpId u) { if (u < live.size() && !live[u]) { live[u] = 1; liveQ.push_back(u); } };
  size_t lqi = 0;
  for (size_t rqi = 0; rqi < rLiveQ.size(); ++rqi) {
    const auto &rn = fg.regions[rLiveQ[rqi]];
    for (UOpId p : rn.params) markLive(p);
    markLive(rn.term);
    for (UOpId s : rn.stmts)
      if (s < fg.nodes.size() && (stmtLocallyEff(s) || ((fg.nodes[s].op == Op::ArrayBuild || fg.nodes[s].op == Op::Reduce) &&
                                                        fg.nodes[s].arg.b < rgnEff.size() && rgnEff[fg.nodes[s].arg.b] != 0))) markLive(s);
    while (lqi < liveQ.size()) {
      const UOpId u = liveQ[lqi++];
      for (UOpId s : fg.nodes[u].src) markLive(s);
      childBuf.clear(); collectChildRegions(fg.nodes[u], childBuf);
      for (RegionId cr : childBuf) if (cr < rgnLive.size() && !rgnLive[cr]) { rgnLive[cr] = 1; rLiveQ.push_back(cr); }
    }
  }

  uint32_t dced = 0;
  for (size_t i = 0; i < fg.nodes.size(); ++i) if (!live[i] && fg.nodes[i].home < rgnReach.size() && rgnReach[fg.nodes[i].home]) ++dced;

  std::vector<RegionId> rRemap(fg.regions.size(), kNoRegion); std::vector<RegionNode> newRgns; newRgns.reserve(rLiveQ.size());
  for (size_t r = 0; r < fg.regions.size(); ++r) if (rgnLive[r]) { rRemap[r] = static_cast<RegionId>(newRgns.size()); newRgns.push_back(std::move(fg.regions[r])); }
  std::vector<UOpId> nRemap(fg.nodes.size(), kNoUOp); std::vector<UOpNode> newNodes; newNodes.reserve(liveQ.size());
  for (size_t i = 0; i < fg.nodes.size(); ++i) if (live[i]) { nRemap[i] = static_cast<UOpId>(newNodes.size()); newNodes.push_back(std::move(fg.nodes[i])); }

  auto mapR = [&](RegionId r) { return r < rRemap.size() ? rRemap[r] : r; };
  for (size_t i = 0; i < newNodes.size(); ++i) {
    newNodes[i].nodeId = static_cast<UOpId>(i); newNodes[i].home = mapR(newNodes[i].home);
    for (UOpId &s : newNodes[i].src) s = nRemap[s]; mapArgRegions(newNodes[i].arg, mapR);
  }
  for (size_t r = 0; r < newRgns.size(); ++r) {
    newRgns[r].rgnId = static_cast<RegionId>(r);
    if (newRgns[r].parent.has_value()) newRgns[r].parent = mapR(*newRgns[r].parent);
    for (UOpId &p : newRgns[r].params) p = nRemap[p];
    std::vector<UOpId> kept;
    for (UOpId s : newRgns[r].stmts) if (s < nRemap.size() && nRemap[s] != kNoUOp) kept.push_back(nRemap[s]);
    newRgns[r].stmts = std::move(kept); newRgns[r].term = nRemap[newRgns[r].term];
  }
  fg.root = mapR(fg.root); fg.nodes = std::move(newNodes); fg.regions = std::move(newRgns);
  return dced;
}

} // namespace idr::rw
