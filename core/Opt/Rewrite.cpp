// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative scoped forward optimizer: pure CSE with memory-barrier eviction,
// constructor eta, StrConcat flattening, DBM guard elimination, constant
// switch folding, and string-writer lowering.

#include "Opt/RewriteInternal.h"

#include <utility>

namespace idr {

namespace {

using namespace idr::rw;

struct ModuleEffSummary {
  ModuleProps props;
  std::unordered_set<std::string_view> pureCallees;
  std::unordered_map<std::string_view, uint8_t> effMap;
};

ModuleEffSummary summarizeModuleEffects(const UIRModule &mod) {
  ModuleEffSummary out; out.props = analyzeModule(mod); out.effMap.reserve(mod.fns.size());
  for (size_t i = 0; i < mod.fns.size(); ++i) {
    out.effMap.emplace(mod.fns[i].fnName, out.props.fns[i].fnEffects);
    if (effectsCanEliminate(out.props.fns[i].fnEffects) && !fnWritesCallerMemory(mod.fns[i])) out.pureCallees.insert(mod.fns[i].fnName);
  }
  return out;
}

RewriteStats rewriteFnWithEffects(FnGraph &fg, const UIRModule *mod, const std::unordered_set<std::string_view> *pureCallees,
                                  const ModuleProps *mp = nullptr, const std::unordered_map<std::string_view, uint8_t> *effMap = nullptr) {
  RewriteStats stats;
  if (fg.regions.empty() || !normalizeDenseIds(fg)) return stats;
  std::vector<UOpId> alias(fg.nodes.size());
  for (size_t i = 0; i < alias.size(); ++i) alias[i] = static_cast<UOpId>(i);
  std::vector<uint8_t> pureDone(fg.nodes.size(), 0), isStmt(fg.nodes.size(), 0);
  for (const auto &rn : fg.regions) for (UOpId s : rn.stmts) if (s < isStmt.size()) isStmt[s] = 1;
  RewriteCtx ctx{fg, alias, pureDone, isStmt, stats};

  auto resolvePure = [&](UOpId rootOp, RegionId curR, ScopeStack &sc, ZoneState &z) -> UOpId {
    rootOp = ctx.resolve(rootOp);
    if (rootOp >= fg.nodes.size() || pureDone[rootOp] || isStmt[rootOp] || opRole(fg.nodes[rootOp].op) != OpRole::RolePure || fg.nodes[rootOp].home != curR) return rootOp;
    std::vector<std::pair<UOpId, size_t>> stk{{rootOp, 0}}; std::unordered_set<UOpId> onStk{rootOp};
    while (!stk.empty()) {
      auto &[u, si] = stk.back();
      if (si < fg.nodes[u].src.size()) {
        const UOpId s = ctx.resolve(fg.nodes[u].src[si++]);
        if (s < fg.nodes.size() && !pureDone[s] && !isStmt[s] && opRole(fg.nodes[s].op) == OpRole::RolePure && fg.nodes[s].home == curR && !onStk.contains(s)) {
          onStk.insert(s); stk.push_back({s, 0});
        }
        continue;
      }
      const UOpId pid = u; onStk.erase(pid); stk.pop_back();
      if (pureDone[pid]) continue;
      pureDone[pid] = 1;
      for (UOpId &s : fg.nodes[pid].src) s = ctx.resolve(s);
      if (auto simp = trySimplifyPure(ctx, pid, curR, sc)) { alias[pid] = ctx.resolve(*simp); recordScalarFacts(ctx, alias[pid], z); continue; }
      if (fg.nodes[pid].flags == 0) {
        if (auto hit = sc.lookupCse(fg, fg.nodes[pid].op, fg.nodes[pid].ty, fg.nodes[pid].src, fg.nodes[pid].arg)) { alias[pid] = *hit; ++stats.csed; continue; }
        sc.layers.back().push_back(CseEntry{fg.nodes[pid].op, fg.nodes[pid].ty, fg.nodes[pid].src, fg.nodes[pid].arg, pid});
      }
      recordScalarFacts(ctx, pid, z);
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
        if (isHeapReadOp(op)) {
          pureDone[sid] = 1;
          if (auto simp = trySimplifyPure(ctx, sid, curR, scopes)) { alias[sid] = ctx.resolve(*simp); recordScalarFacts(ctx, alias[sid], zone); continue; }
          if (fg.nodes[sid].flags == 0) {
            if (auto hit = scopes.lookupCse(fg, op, fg.nodes[sid].ty, fg.nodes[sid].src, fg.nodes[sid].arg)) { alias[sid] = *hit; ++stats.csed; continue; }
            scopes.layers.back().push_back(CseEntry{op, fg.nodes[sid].ty, fg.nodes[sid].src, fg.nodes[sid].arg, sid});
          }
          newStmts.push_back(sid); recordScalarFacts(ctx, sid, zone); continue;
        }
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
                std::string m = prev->strVal + cv->strVal;
                flat.back() = ctx.emitConstIn(curR, scopes, Ty::str(), ConstVal::str(std::move(m))); changed = true; return;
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
          if (flat.size() == 1) { alias[sid] = flat[0]; ++stats.folded; continue; }
          if (changed) { fg.nodes[sid].src = std::move(flat); ++stats.folded; }
          newStmts.push_back(sid); continue;
        }
        bool barrier = opWritesMemory(op) || op == Op::Apply;
        if (op == Op::ExtCall && fg.nodes[sid].arg.tag == ArgTag::ExtSym) { if (const ExtSym *sym = resolveExtSym(fg.nodes[sid].arg)) barrier = (sym->mem == MemEffect::MemWrite || sym->writesRc); }
        else if (op == Op::Hole && fg.nodes[sid].arg.tag == ArgTag::Hole) barrier = (static_cast<HoleKind>(fg.nodes[sid].arg.sub) == HoleKind::Fill);
        if (barrier) scopes.barrierHeapReads();
        if (op == Op::Con && fg.nodes[sid].arg.tag == ArgTag::Con) {
          if (mod && fg.nodes[sid].arg.mask == 0 && fg.nodes[sid].flags == 0 && !fg.nodes[sid].src.empty()) {
            const uint32_t sId = fg.nodes[sid].arg.a, cId = fg.nodes[sid].arg.b;
            const SumDecl *sDef = mod->findSum(sId);
            if (sDef && cId < sDef->ctors.size() && sDef->ctors[cId].size() == fg.nodes[sid].src.size()) {
              UOpId base = kNoUOp; bool etaOk = true;
              for (size_t fi = 0; fi < fg.nodes[sid].src.size(); ++fi) {
                const UOpId fv = ctx.resolve(fg.nodes[sid].src[fi]);
                if (fv >= fg.nodes.size() || fg.nodes[fv].op != Op::Field || fg.nodes[fv].arg.tag != ArgTag::Field || fg.nodes[fv].src.size() != 1 ||
                    fg.nodes[fv].arg.a != sId || fg.nodes[fv].arg.b != cId || fg.nodes[fv].arg.c != static_cast<uint32_t>(fi)) { etaOk = false; break; }
                const UOpId cand = ctx.resolve(fg.nodes[fv].src[0]);
                if (fi == 0) base = cand; else if (cand != base) { etaOk = false; break; }
              }
              if (etaOk && base < fg.nodes.size() && fg.nodes[base].ty == fg.nodes[sid].ty && !(fg.nodes[base].op == Op::Con && fg.nodes[base].arg.mask != 0) && !resetTargets.contains(base)) {
                alias[sid] = base; ++stats.folded; continue;
              }
            }
          }
          scopes.conLayers.back()[sid] = ConInfo{fg.nodes[sid].arg.a, fg.nodes[sid].arg.b, fg.nodes[sid].arg.mask, fg.nodes[sid].src};
        }
        if (op == Op::Join || op == Op::Loop || op == Op::ArrayBuild || op == Op::Range || op == Op::Reduce) {
          ScopeStack cs = scopes; if (op == Op::Loop || op == Op::Range || op == Op::Reduce) cs.barrierHeapReads();
          rgnWork.push_back({fg.nodes[sid].arg.b, zone, std::move(cs)});
        } else if (op == Op::Lambda || op == Op::MemoDelay || op == Op::ArrayUpdate) rgnWork.push_back({fg.nodes[sid].arg.b, ZoneState{}, ScopeStack{}});
        newStmts.push_back(sid);
      }

      if (curTerm >= fg.nodes.size()) break;
      for (size_t k = 0; k < fg.nodes[curTerm].src.size(); ++k) { const UOpId nv = resolvePure(fg.nodes[curTerm].src[k], curR, scopes, zone); fg.nodes[curTerm].src[k] = nv; }
      if (fg.nodes[curTerm].op == Op::Switch && fg.nodes[curTerm].arg.tag == ArgTag::Switch && fg.nodes[curTerm].src.size() == 1) {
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
              ++stats.switchesFolded;
              for (auto &nd : fg.nodes) if (nd.home == chosen) nd.home = curR;
              for (auto &rn : fg.regions) if (rn.parent && *rn.parent == chosen) rn.parent = curR;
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
        if (scrut < fg.nodes.size() && fg.nodes[scrut].ty.tag == TyTag::TBool && arms.size() == 1 && arms[0].key.fitsInt64()) refineBool(ctx, scrut, arms[0].key.toInt64() == 0, defZ);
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
  lowerStringWriters(mod);
  return total;
}

} // namespace idr
