// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Reachability, bottom-up region side-effect summary, effect-gated dead code
// elimination, and dense ID compaction for FnGraph.

#include "Opt/RewriteInternal.h"

namespace idr::rw {

uint32_t dceAndCompactFn(FnGraph &fg, const UIRModule *mod, const std::unordered_set<std::string_view> *pureCallees,
                         const ModuleProps *mp, const std::unordered_map<std::string_view, uint8_t> *effMap) {
  std::vector<uint8_t> rgnReach;
  const std::vector<RegionId> rQueue = collectReachableRegions(fg, rgnReach);
  const FnProps localProps = (mod && mp && effMap) ? analyzeFnWithProps(fg, *mod, *mp, *effMap) : analyzeFn(fg, mod);
  auto stmtLocallyEff = [&](UOpId id) -> bool {
    const auto &nd = fg.nodes[id];
    if (!effectsCanEliminate(id < localProps.nodes.size() ? localProps.nodes[id].effects : 0x1Fu)) return true;
    if (nd.op == Op::Call) return !(nd.arg.tag == ArgTag::Call && pureCallees && pureCallees->contains(nd.arg.name));
    if (nd.op == Op::ExtCall) { const ExtSym *sym = nd.arg.tag == ArgTag::ExtSym ? resolveExtSym(nd.arg) : nullptr; return !(sym && sym->canHashCons()); }
    return opWritesMemory(nd.op) || nd.op == Op::Barrier || nd.op == Op::Join || nd.op == Op::Loop || nd.op == Op::Range;
  };

  std::vector<uint8_t> rgnEff(fg.regions.size(), 0u);
  auto anyEffChild = [&](const UOpNode &nd) {
    bool eff = false;
    forEachArgRegion(nd.arg, [&](RegionId cr) { if (cr < rgnEff.size() && rgnEff[cr]) eff = true; }, false);
    return eff;
  };
  for (size_t qi = rQueue.size(); qi > 0u; --qi) {
    const RegionId r = rQueue[qi - 1u]; const auto &rn = fg.regions[r]; bool eff = false;
    for (UOpId s : rn.stmts) if (s < fg.nodes.size() && (stmtLocallyEff(s) || anyEffChild(fg.nodes[s]))) { eff = true; break; }
    if (!eff && rn.term < fg.nodes.size())
      eff = !effectsCanEliminate(rn.term < localProps.nodes.size() ? localProps.nodes[rn.term].effects : 0u) || anyEffChild(fg.nodes[rn.term]);
    rgnEff[r] = eff ? 1u : 0u;
  }

  std::vector<uint8_t> live(fg.nodes.size(), 0u), rgnLive(fg.regions.size(), 0u);
  std::vector<UOpId> liveQ; std::vector<RegionId> rLiveQ{fg.root}; rgnLive[fg.root] = 1u;
  auto markLive = [&](UOpId u) { if (u < live.size() && !live[u]) { live[u] = 1u; liveQ.push_back(u); } };
  size_t lqi = 0u;
  for (size_t rqi = 0u; rqi < rLiveQ.size(); ++rqi) {
    const auto &rn = fg.regions[rLiveQ[rqi]];
    for (UOpId p : rn.params) markLive(p);
    markLive(rn.term);
    for (UOpId s : rn.stmts)
      if (s < fg.nodes.size() && (stmtLocallyEff(s) || ((fg.nodes[s].op == Op::ArrayBuild || fg.nodes[s].op == Op::Reduce) &&
                                                        fg.nodes[s].arg.b < rgnEff.size() && rgnEff[fg.nodes[s].arg.b] != 0u))) markLive(s);
    while (lqi < liveQ.size()) {
      const UOpNode &nd = fg.nodes[liveQ[lqi++]];
      for (UOpId s : nd.src) markLive(s);
      forEachArgRegion(nd.arg, [&](RegionId cr) { if (cr < rgnLive.size() && !rgnLive[cr]) { rgnLive[cr] = 1u; rLiveQ.push_back(cr); } }, false);
    }
  }

  uint32_t dced = 0u;
  for (size_t i = 0u; i < fg.nodes.size(); ++i) if (!live[i] && fg.nodes[i].home < rgnReach.size() && rgnReach[fg.nodes[i].home]) ++dced;
  compactFnGraphPred(fg, [&](UOpId id) { return live[id] != 0u; }, [&](RegionId r) { return rgnLive[r] != 0u; }, false, true);
  return dced;
}

} // namespace idr::rw
