// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Static .rodata promotion for pure non-promised constant constructor cells.

#include "Mem/MemoryInternal.h"

#include <optional>
#include <utility>
#include <vector>

namespace idr::mem {

void runStaticPromotion(UIRModule &mod, const ModuleProps &props, MemoryStats &stats) {
  for (FnGraph &fg : mod.fns) {
    if (fg.nodes.empty()) continue;
    std::vector<std::optional<uint32_t>> nodeStaticId(maxNodeId(fg) + 1u, std::nullopt);
    for (bool changed = true; changed;) {
      changed = false;
      for (UOpNode &nd : fg.nodes) {
        if (nd.op != Op::Con || (nd.flags & NF_STATIC_CELL) != 0u || nd.arg.mask != 0u ||
            props.tyCoveredPromise(mod, nd.ty)) continue;
        const bool allConst = std::all_of(nd.src.begin(), nd.src.end(), [&](UOpId s) {
          const UOpNode *sn = fg.findNode(s);
          return sn && (sn->op == Op::Const ||
                        (sn->op == Op::Con && (sn->flags & NF_STATIC_CELL) != 0u &&
                         s < nodeStaticId.size() && nodeStaticId[s].has_value()));
        });
        if (!allConst) continue;

        std::vector<ConstVal> fields;
        std::vector<std::optional<uint32_t>> refs;
        fields.reserve(nd.src.size()); refs.reserve(nd.src.size());
        for (UOpId s : nd.src) {
          const UOpNode *sn = fg.findNode(s);
          fields.push_back(sn->op == Op::Const ? sn->arg.constVal : ConstVal::unit());
          refs.push_back(sn->op == Op::Const ? std::nullopt : nodeStaticId[s]);
        }
        auto it = std::find_if(mod.staticCells.begin(), mod.staticCells.end(), [&](const StaticCell &ex) {
          return ex.sumId == nd.arg.a && ex.ctorId == nd.arg.b && ex.fields == fields && ex.refFields == refs;
        });
        const uint32_t sid = (it != mod.staticCells.end()) ? it->staticId : static_cast<uint32_t>(mod.staticCells.size());
        if (it == mod.staticCells.end()) mod.staticCells.push_back({sid, nd.arg.a, nd.arg.b, std::move(fields), std::move(refs)});
        nd.flags |= NF_STATIC_CELL;
        nodeStaticId[nd.nodeId] = sid;
        ++stats.staticPromoted;
        changed = true;
      }
    }
  }
}

} // namespace idr::mem
