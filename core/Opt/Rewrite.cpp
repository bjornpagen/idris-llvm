// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative scoped forward optimizer: pure CSE with memory-barrier eviction,
// constructor eta, StrConcat flattening, DBM guard elimination, constant
// switch folding, and string-writer lowering.

#include "Opt/RewriteInternal.h"

#include <utility>

namespace idr {

namespace rw {

ModuleEffSummary summarizeModuleEffects(const UIRModule &mod) {
  ModuleEffSummary out; out.props = analyzeModule(mod); out.effMap.reserve(mod.fns.size());
  for (size_t i = 0; i < mod.fns.size(); ++i) {
    out.effMap.emplace(mod.fns[i].fnName, out.props.fns[i].fnEffects);
    if (effectsCanEliminate(out.props.fns[i].fnEffects) && !fnWritesCallerMemory(mod.fns[i])) out.pureCallees.insert(mod.fns[i].fnName);
  }
  return out;
}

} // namespace rw

namespace {

using namespace idr::rw;

void sinkConToUses(FnGraph &fg) {
  const size_t nR = fg.regions.size(), nN = fg.nodes.size();
  if (nR < 2u || nN == 0u || fg.root >= nR) return;
  std::vector<std::vector<UOpId>> users(nN);
  for (const UOpNode &nd : fg.nodes) {
    if (nd.op == Op::Dup || nd.op == Op::Drop || nd.op == Op::Reset || nd.op == Op::Reuse || nd.op == Op::Hole) return;
    for (UOpId s : nd.src) if (s < nN) users[s].push_back(nd.nodeId);
  }
  std::vector<uint32_t> depth(nR, 0u); std::vector<uint8_t> seen(nR, 0u);
  const std::vector<RegionId> order = collectSubtreeRegions(fg, fg.root);
  for (RegionId r : order) { seen[r] = 1u; if (fg.regions[r].parent) depth[r] = depth[*fg.regions[r].parent] + 1u; }
  auto lcaR = [&](RegionId a, RegionId b) {
    while (depth[a] > depth[b] && fg.regions[a].parent) a = *fg.regions[a].parent;
    while (depth[b] > depth[a] && fg.regions[b].parent) b = *fg.regions[b].parent;
    while (a != b && fg.regions[a].parent && fg.regions[b].parent) { a = *fg.regions[a].parent; b = *fg.regions[b].parent; }
    return a;
  };
  for (size_t oi = order.size(); oi > 0u; --oi) {
    const RegionId r = order[oi - 1u]; auto &stmts = fg.regions[r].stmts;
    for (size_t si = stmts.size(); si > 0u; --si) {
      const UOpId cid = stmts[si - 1u];
      if (cid >= nN || fg.nodes[cid].op != Op::Con || fg.nodes[cid].arg.mask != 0u || fg.nodes[cid].flags != 0u || users[cid].empty()) continue;
      RegionId lca = fg.nodes[users[cid][0]].home;
      if (lca >= nR || !seen[lca]) continue;
      for (size_t ui = 1u; ui < users[cid].size() && lca != r; ++ui) {
        const RegionId h = fg.nodes[users[cid][ui]].home;
        lca = (h < nR && seen[h]) ? lcaR(lca, h) : r;
      }
      if (lca == r) continue;
      std::vector<RegionId> path;
      for (RegionId c = lca; c != r && c < nR; c = *fg.regions[c].parent) { path.push_back(c); if (!fg.regions[c].parent) { path.clear(); break; } }
      RegionId dst = r;
      for (size_t pi = path.size(); pi > 0u; --pi) {
        const RegionKind rk = fg.regions[path[pi - 1u]].kind;
        if (rk != RegionKind::SwitchArm && rk != RegionKind::Join) break;
        dst = path[pi - 1u];
      }
      if (dst == r) continue;
      stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(si - 1u));
      fg.nodes[cid].home = dst; fg.regions[dst].stmts.insert(fg.regions[dst].stmts.begin(), cid);
    }
  }
}

RewriteStats rewriteFnWithEffects(FnGraph &fg, const UIRModule *mod, const std::unordered_set<std::string_view> *pureCallees,
                                  const ModuleProps *mp = nullptr, const std::unordered_map<std::string_view, uint8_t> *effMap = nullptr) {
  RewriteStats stats;
  if (fg.regions.empty() || !normalizeDenseIds(fg)) return stats;
  std::vector<UOpId> alias(fg.nodes.size());
  for (size_t i = 0; i < alias.size(); ++i) alias[i] = static_cast<UOpId>(i);
  std::vector<uint8_t> pureDone(fg.nodes.size(), 0u), isStmt(fg.nodes.size(), 0u);
  for (const auto &rn : fg.regions) for (UOpId s : rn.stmts) if (s < isStmt.size()) isStmt[s] = 1u;
  RewriteCtx ctx{fg, alias, pureDone, isStmt, stats};

  auto simplifyOrCse = [&](UOpId pid, RegionId curR, ScopeStack &sc, ZoneState &z) -> bool {
    if (auto simp = trySimplifyPure(ctx, pid, curR, sc)) { alias[pid] = ctx.resolve(*simp); recordScalarFacts(ctx, alias[pid], z); return false; }
    if (fg.nodes[pid].flags == 0u) {
      const auto &nd = fg.nodes[pid];
      if (auto hit = sc.lookupCse(fg, nd.op, nd.ty, nd.src, nd.arg)) { alias[pid] = *hit; ++stats.csed; return false; }
      sc.layers.back().push_back(CseEntry{nd.op, nd.ty, nd.src, nd.arg, pid});
    }
    recordScalarFacts(ctx, pid, z);
    return true;
  };

  auto resolvePure = [&](UOpId rootOp, RegionId curR, ScopeStack &sc, ZoneState &z) -> UOpId {
    rootOp = ctx.resolve(rootOp);
    auto isLocalPure = [&](UOpId u) { return u < fg.nodes.size() && !pureDone[u] && !isStmt[u] && opRole(fg.nodes[u].op) == OpRole::RolePure && fg.nodes[u].home == curR; };
    if (!isLocalPure(rootOp)) return rootOp;
    std::vector<std::pair<UOpId, size_t>> stk{{rootOp, 0u}}; std::unordered_set<UOpId> onStk{rootOp};
    while (!stk.empty()) {
      auto &[u, si] = stk.back();
      if (si < fg.nodes[u].src.size()) {
        const UOpId s = ctx.resolve(fg.nodes[u].src[si++]);
        if (isLocalPure(s) && !onStk.contains(s)) { onStk.insert(s); stk.push_back({s, 0u}); }
        continue;
      }
      const UOpId pid = u; onStk.erase(pid); stk.pop_back();
      if (pureDone[pid]) continue;
      pureDone[pid] = 1u;
      for (UOpId &s : fg.nodes[pid].src) s = ctx.resolve(s);
      (void)simplifyOrCse(pid, curR, sc, z);
    }
    return ctx.resolve(rootOp);
  };

  std::unordered_set<UOpId> resetTargets;
  for (const auto &nd : fg.nodes) if (nd.op == Op::Reset && !nd.src.empty()) resetTargets.insert(nd.src[0]);
  struct RegionWork { RegionId rid; ZoneState zone; ScopeStack scopes; };
  std::vector<RegionWork> rgnWork{{fg.root, ZoneState{}, ScopeStack{}}};

  while (!rgnWork.empty()) {
    RegionWork rw = std::move(rgnWork.back()); rgnWork.pop_back();
    const RegionId curR = rw.rid;
    if (curR >= fg.regions.size()) continue;
    ZoneState &zone = rw.zone; ScopeStack &scopes = rw.scopes; scopes.push(curR);
    std::vector<UOpId> newStmts, pending = fg.regions[curR].stmts;
    UOpId curTerm = fg.regions[curR].term;
    while (true) {
      for (UOpId sid : pending) {
        if (sid >= fg.nodes.size()) continue;
        for (size_t k = 0; k < fg.nodes[sid].src.size(); ++k) { const UOpId nv = resolvePure(fg.nodes[sid].src[k], curR, scopes, zone); fg.nodes[sid].src[k] = nv; }
        const Op op = fg.nodes[sid].op;
        if (isHeapReadOp(op)) { pureDone[sid] = 1u; if (simplifyOrCse(sid, curR, scopes, zone)) newStmts.push_back(sid); continue; }
        if (op == Op::Guard) {
          if (checkGuardRedundant(ctx, fg.nodes[sid], zone)) { alias[sid] = fg.nodes[sid].src[0]; ++stats.guardsEliminated; continue; }
          recordGuardFacts(fg.nodes[sid], zone); newStmts.push_back(sid); continue;
        }
        if (op == Op::StrConcat) {
          const std::vector<UOpId> origSrc = fg.nodes[sid].src; std::vector<UOpId> flat; bool changed = false;
          auto pushPart = [&](UOpId p) {
            const ConstVal *cv = ctx.getConst(p);
            if (cv && cv->tag == ConstTag::Str && cv->strVal.empty()) { changed = true; return; }
            if (cv && cv->tag == ConstTag::Str && !flat.empty())
              if (const ConstVal *prev = ctx.getConst(flat.back()); prev && prev->tag == ConstTag::Str) {
                flat.back() = ctx.emitConstIn(curR, scopes, Ty::str(), ConstVal::str(prev->strVal + cv->strVal)); changed = true; return;
              }
            flat.push_back(p);
          };
          for (UOpId s : origSrc) {
            s = ctx.resolve(s);
            if (s < fg.nodes.size() && fg.nodes[s].op == Op::StrConcat) {
              changed = true; const std::vector<UOpId> ins = fg.nodes[s].src; for (UOpId in : ins) pushPart(ctx.resolve(in));
            } else pushPart(s);
          }
          if (flat.empty()) { alias[sid] = ctx.emitConstIn(curR, scopes, Ty::str(), ConstVal::str("")); ++stats.folded; continue; }
          if (flat.size() == 1u) { alias[sid] = flat[0]; ++stats.folded; continue; }
          if (changed) { fg.nodes[sid].src = std::move(flat); ++stats.folded; }
          newStmts.push_back(sid); continue;
        }
        if (op == Op::ExtCall && fg.nodes[sid].arg.tag == ArgTag::ExtSym) {
          if (const ExtSym *sym = resolveExtSym(fg.nodes[sid].arg)) {
            std::vector<ConstVal> cargs; bool allC = !fg.nodes[sid].src.empty();
            for (UOpId s : fg.nodes[sid].src) { if (const ConstVal *cv = ctx.getConst(s)) cargs.push_back(*cv); else { allC = false; break; } }
            if (allC) if (auto f = evalExtCallConst(sym->symId, fg.nodes[sid].ty, cargs)) {
              alias[sid] = ctx.emitConstIn(curR, scopes, fg.nodes[sid].ty, std::move(*f)); ++stats.folded; continue;
            }
          }
        }
        bool barrier = opWritesMemory(op) || op == Op::Apply;
        if (op == Op::ExtCall && fg.nodes[sid].arg.tag == ArgTag::ExtSym) { if (const ExtSym *sym = resolveExtSym(fg.nodes[sid].arg)) barrier = (sym->mem == MemEffect::MemWrite || sym->writesRc); }
        else if (op == Op::Hole && fg.nodes[sid].arg.tag == ArgTag::Hole) barrier = (static_cast<HoleKind>(fg.nodes[sid].arg.sub) == HoleKind::Fill);
        if (barrier) scopes.barrierHeapReads(op == Op::Reset || op == Op::Drop);
        if (op == Op::Con && fg.nodes[sid].arg.tag == ArgTag::Con) {
          const auto &cnd = fg.nodes[sid];
          if (mod && cnd.arg.mask == 0u && cnd.flags == 0u && !cnd.src.empty()) {
            const uint32_t sId = cnd.arg.a, cId = cnd.arg.b; const SumDecl *sDef = mod->findSum(sId);
            if (sDef && cId < sDef->ctors.size() && sDef->ctors[cId].size() == cnd.src.size()) {
              UOpId base = kNoUOp; bool etaOk = true;
              for (size_t fi = 0; fi < cnd.src.size(); ++fi) {
                const UOpId fv = ctx.resolve(cnd.src[fi]);
                if (fv >= fg.nodes.size() || fg.nodes[fv].op != Op::Field || fg.nodes[fv].arg.tag != ArgTag::Field || fg.nodes[fv].src.size() != 1u ||
                    fg.nodes[fv].arg.a != sId || fg.nodes[fv].arg.b != cId || fg.nodes[fv].arg.c != static_cast<uint32_t>(fi)) { etaOk = false; break; }
                const UOpId cand = ctx.resolve(fg.nodes[fv].src[0]);
                if (fi == 0u) base = cand; else if (cand != base) { etaOk = false; break; }
              }
              if (etaOk && base < fg.nodes.size() && fg.nodes[base].ty == cnd.ty && !(fg.nodes[base].op == Op::Con && fg.nodes[base].arg.mask != 0u) && !resetTargets.contains(base)) {
                alias[sid] = base; ++stats.folded; continue;
              }
            }
          }
          if (!resetTargets.contains(sid))
            scopes.conLayers.back()[sid] = ConInfo{cnd.arg.a, cnd.arg.b, cnd.arg.mask, cnd.src};
        }
        if (op == Op::Join || op == Op::Loop || op == Op::ArrayBuild || op == Op::Range || op == Op::Reduce) {
          ScopeStack cs = scopes; cs.barrierHeapReads(); rgnWork.push_back({fg.nodes[sid].arg.b, zone, std::move(cs)});
        } else if (op == Op::Lambda || op == Op::MemoDelay || op == Op::ArrayUpdate) rgnWork.push_back({fg.nodes[sid].arg.b, ZoneState{}, ScopeStack{}});
        newStmts.push_back(sid);
      }

      if (curTerm >= fg.nodes.size()) break;
      for (size_t k = 0; k < fg.nodes[curTerm].src.size(); ++k) { const UOpId nv = resolvePure(fg.nodes[curTerm].src[k], curR, scopes, zone); fg.nodes[curTerm].src[k] = nv; }
      if (fg.nodes[curTerm].op == Op::Switch && fg.nodes[curTerm].arg.tag == ArgTag::Switch && fg.nodes[curTerm].src.size() == 1u) {
        const UOpId scrut = fg.nodes[curTerm].src[0];
        if (const ConstVal *cv = ctx.getConst(scrut)) {
          std::optional<BigIntVal> kv;
          if (cv->tag == ConstTag::Bits) kv = cv->sign == Signedness::Signed ? BigIntVal::fromInt64(toSigned(cv->width, rawBitsOf(*cv))) : BigIntVal::fromUInt64(rawBitsOf(*cv));
          else if (cv->tag == ConstTag::Bool) kv = BigIntVal::fromInt64(cv->boolVal ? 1 : 0);
          else if (cv->tag == ConstTag::Char) kv = BigIntVal::fromUInt64(cv->charVal);
          if (kv) {
            RegionId chosen = fg.nodes[curTerm].arg.b;
            for (const auto &arm : fg.nodes[curTerm].arg.switchArms) if (arm.key == *kv) { chosen = arm.target; break; }
            if (chosen < fg.regions.size() && fg.regions[chosen].params.empty()) {
              ++stats.switchesFolded; reparentRegion(fg, chosen, curR);
              pending = fg.regions[chosen].stmts; curTerm = fg.regions[chosen].term; continue;
            }
          }
        }
        const auto arms = fg.nodes[curTerm].arg.switchArms; const RegionId defR = fg.nodes[curTerm].arg.b;
        bool hasZero = false; ZoneState defZ = zone;
        for (const auto &arm : arms) {
          ZoneState armZ = zone;
          if (arm.key.fitsInt64()) {
            const int64_t k = arm.key.toInt64(); armZ.addEqConst(scrut, k); if (k == 0) hasZero = true;
            if (scrut < fg.nodes.size() && fg.nodes[scrut].ty.tag == TyTag::TBool) refineBool(ctx, scrut, k != 0, armZ);
          }
          rgnWork.push_back({arm.target, std::move(armZ), scopes});
        }
        if (hasZero) defZ.nonZero.insert(scrut);
        if (scrut < fg.nodes.size() && fg.nodes[scrut].ty.tag == TyTag::TBool && arms.size() == 1u && arms[0].key.fitsInt64()) refineBool(ctx, scrut, arms[0].key.toInt64() == 0, defZ);
        rgnWork.push_back({defR, std::move(defZ), scopes});
      } else if (fg.nodes[curTerm].op == Op::Wait && fg.nodes[curTerm].arg.tag == ArgTag::Wait) {
        ScopeStack ws = scopes; ws.barrierHeapReads();
        rgnWork.push_back({fg.nodes[curTerm].arg.b, zone, ws}); rgnWork.push_back({fg.nodes[curTerm].arg.c, zone, std::move(ws)});
      }
      break;
    }
    fg.regions[curR].stmts = std::move(newStmts); fg.regions[curR].term = curTerm;
  }
  for (auto &nd : fg.nodes) for (UOpId &s : nd.src) s = ctx.resolve(s);
  stats.dced = dceAndCompactFn(fg, mod, pureCallees, mp, effMap);
  sinkConToUses(fg);
  return stats;
}

} // namespace

RewriteStats rewriteFn(FnGraph &fg, const UIRModule *mod) {
  if (!mod) return rewriteFnWithEffects(fg, nullptr, nullptr);
  const ModuleEffSummary es = summarizeModuleEffects(*mod);
  return rewriteFnWithEffects(fg, mod, &es.pureCallees, &es.props, &es.effMap);
}

RewriteStats rewriteModule(UIRModule &mod) {
  inlineSingleUseTailCalls(mod);
  for (auto &fg : mod.fns) inlineNonEscapingMemos(fg);
  const ModuleEffSummary es = summarizeModuleEffects(mod);
  RewriteStats total;
  for (auto &fg : mod.fns) {
    const RewriteStats s = rewriteFnWithEffects(fg, &mod, &es.pureCallees, &es.props, &es.effMap);
    total.folded += s.folded; total.csed += s.csed; total.guardsEliminated += s.guardsEliminated;
    total.switchesFolded += s.switchesFolded; total.dced += s.dced;
  }
  memoizePureCafs(mod, es.props);
  lowerStringWriters(mod);
  return total;
}

} // namespace idr
