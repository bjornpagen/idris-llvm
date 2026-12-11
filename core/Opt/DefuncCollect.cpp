// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Defunctionalization analysis: lambda/apply collection and deterministic
// closed-sum environment allocation.

#include "Opt/DefuncInternal.h"

namespace idr::defunc {

namespace {

std::optional<Ty> inferLambdaRetTy(const UIRModule &mod, const FnGraph &fg, RegionId bodyRgn) {
  std::optional<Ty> tailFallback;
  const size_t lim = fg.regions.size() + 1u;
  for (const RegionNode &rn : fg.regions) {
    RegionId cur = rn.rgnId; bool ok = false;
    for (size_t s = 0u; s < lim; ++s) {
      if (cur == bodyRgn) { ok = true; break; }
      const RegionNode *cr = fg.findRegion(cur);
      if (!cr || isValueSubRegion(cr->kind) || !cr->parent) break;
      cur = *cr->parent;
    }
    if (!ok) continue;
    const UOpNode *term = fg.findNode(rn.term);
    if (!term) continue;
    if (term->op == Op::Return) {
      if (term->src.size() == 1u) if (const UOpNode *rv = fg.findNode(term->src[0])) return rv->ty;
      return Ty::unit();
    }
    if (term->op == Op::TailCall && !tailFallback) if (const FnGraph *c = mod.findFn(term->arg.name)) tailFallback = c->retTy;
  }
  return tailFallback;
}

} // namespace

Ty rewriteClosureTy(const Ty &root, const std::unordered_map<uint32_t, uint32_t> &closToSum) {
  Ty out = root;
  for (std::vector<Ty *> work{&out}; !work.empty();) {
    Ty *cur = work.back(); work.pop_back();
    if (cur->tag == TyTag::TClosure) {
      if (auto it = closToSum.find(cur->meta); it != closToSum.end()) *cur = Ty::sum(it->second);
      continue;
    }
    for (Ty &child : cur->elems) work.push_back(&child);
  }
  return out;
}

DefuncPlan collectAndAllocateClosureSums(UIRModule &mod, DefuncStats &stats) {
  DefuncPlan plan; plan.origFnCount = mod.fns.size();
  auto ensureFamily = [&](uint32_t closId) -> ClosFamily & {
    auto [it, ins] = plan.familiesById.emplace(closId, ClosFamily{});
    if (ins) { it->second.closId = closId; it->second.dispatchName = "__idris_apply_clos_" + std::to_string(closId); plan.sortedClosIds.push_back(closId); }
    return it->second;
  };
  for (size_t fnIdx = 0u; fnIdx < plan.origFnCount; ++fnIdx) {
    const FnGraph &fg = mod.fns[fnIdx]; const size_t lim = fg.regions.size() + 1u;
    for (const UOpNode &nd : fg.nodes) {
      if (nd.op == Op::Lambda) {
        const RegionNode *br = fg.findRegion(nd.arg.b);
        if (!br) continue;
        uint32_t depth = 0u;
        for (std::optional<RegionId> cur = br->parent; cur && depth < lim; ++depth) { const RegionNode *p = fg.findRegion(*cur); if (!p) break; cur = p->parent; }
        LambdaSite site{static_cast<uint32_t>(fnIdx), nd.arg.a, depth, 0u, 0u, nd.nodeId, nd.arg.b,
                        "__idris_lam_" + std::to_string(fnIdx) + "_" + std::to_string(nd.nodeId), {}, {}, Ty::unit(), false};
        const size_t nArgs = br->params.size() >= nd.src.size() ? (br->params.size() - nd.src.size()) : 0u;
        for (size_t i = 0u; i < nArgs; ++i) { const UOpNode *pn = fg.findNode(br->params[i]); site.argTys.push_back(pn ? pn->ty : Ty::unit()); }
        for (UOpId c : nd.src) { const UOpNode *cn = fg.findNode(c); site.capTys.push_back(cn ? cn->ty : Ty::unit()); }
        if (auto inf = inferLambdaRetTy(mod, fg, nd.arg.b)) { site.retTy = *inf; site.hasRetTy = true; }
        ClosFamily &fam = ensureFamily(nd.arg.a); site.ctorId = static_cast<uint32_t>(fam.lambdaIndices.size());
        if (!fam.hasArgTys) { fam.argTys = site.argTys; fam.hasArgTys = true; }
        if (!fam.hasRetTy && site.hasRetTy) { fam.retTy = site.retTy; fam.hasRetTy = true; }
        fam.lambdaIndices.push_back(plan.allLambdas.size()); plan.allLambdas.push_back(std::move(site));
      } else if (nd.op == Op::Apply && !nd.src.empty()) {
        plan.hasAnyApply = true; const UOpNode *cn = fg.findNode(nd.src[0]);
        if (!cn || cn->ty.tag != TyTag::TClosure) continue;
        ClosFamily &fam = ensureFamily(cn->ty.meta);
        if (!fam.hasArgTys) {
          for (size_t i = 1u; i < nd.src.size(); ++i) { const UOpNode *an = fg.findNode(nd.src[i]); fam.argTys.push_back(an ? an->ty : Ty::unit()); }
          fam.hasArgTys = true;
        }
        if (!fam.hasRetTy) { fam.retTy = nd.ty; fam.hasRetTy = true; }
      }
    }
  }
  if (plan.allLambdas.empty() && !plan.hasAnyApply) return plan;
  std::sort(plan.sortedClosIds.begin(), plan.sortedClosIds.end());
  uint32_t nextSumId = 0u; for (const SumDecl &sd : mod.sums) nextSumId = std::max(nextSumId, sd.sumId + 1u);
  for (uint32_t cid : plan.sortedClosIds) { ClosFamily &f = plan.familiesById.at(cid); f.sumId = nextSumId++; plan.closToSum.emplace(cid, f.sumId); }
  for (uint32_t cid : plan.sortedClosIds) {
    const ClosFamily &fam = plan.familiesById.at(cid); SumDecl decl{fam.sumId, {}, false};
    for (size_t idx : fam.lambdaIndices) {
      std::vector<Ty> fields; for (const Ty &ct : plan.allLambdas[idx].capTys) fields.push_back(rewriteClosureTy(ct, plan.closToSum));
      decl.ctors.push_back(std::move(fields));
    }
    mod.sums.push_back(std::move(decl)); ++stats.sumsCreated;
  }
  return plan;
}

} // namespace idr::defunc
