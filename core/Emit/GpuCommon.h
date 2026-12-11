// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Shared Rangeify GPU kernel utilities, pure-DAG scheduler, and MMA /
// online-norm / warp-reduction matchers shared by Emit/Metal and Emit/PTX.
#ifndef IDR_EMIT_GPU_COMMON_H
#define IDR_EMIT_GPU_COMMON_H

#include "Arrays.h"
#include "UOp.h"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace idr::gpu {

struct ArrayViewInfo { UOpId base = kNoUOp, offset = kNoUOp; std::vector<UOpId> strides; };
struct MmaMatch {
  size_t aIdx = 0, bIdx = 0, cIdx = 0; std::vector<size_t> scalars;
  UOpId mNode = kNoUOp, nNode = kNoUOp, kNode = kNoUOp, rowParam = kNoUOp, colParam = kNoUOp, redNode = kNoUOp, storeVal = kNoUOp;
  std::vector<UOpId> epiNodes;
};
struct WarpReduceMatch {
  const RegionNode *workR = nullptr, *bodyR = nullptr; const UOpNode *redNd = nullptr;
  size_t redPos = 0; UOpId rowParam = kNoUOp, rowsNode = kNoUOp;
};
enum class NormKind : uint8_t { Softmax = 0, LayerNorm = 1 };
struct OnlineNormMatch {
  NormKind kind = NormKind::Softmax; bool hasRows = false; size_t inIdx = 0, outIdx = 0;
  std::optional<size_t> gammaIdx, betaIdx, epsIdx; UOpId rowsNode = kNoUOp, colsNode = kNoUOp; float epsLit = 1e-5f;
};

inline uint32_t maxNodeId(const FnGraph &fg) {
  uint32_t m = 0; for (const UOpNode &n : fg.nodes) m = std::max(m, n.nodeId); return m;
}
inline std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id) {
  const UOpNode *n = fg.findNode(id);
  return (n && n->op == Op::Const && n->arg.tag == ArgTag::Const &&
          n->arg.constVal.tag == ConstTag::Bits && n->arg.constVal.intVal.fitsInt64())
             ? std::optional<int64_t>(n->arg.constVal.intVal.toInt64()) : std::nullopt;
}
inline uint32_t rangeDepth(const FnGraph &fg, RegionId cur) {
  uint32_t d = 0;
  for (size_t s = 0; s <= fg.regions.size(); ++s) {
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn) break;
    if (rn->kind == RegionKind::RangeBody) ++d;
    if (!rn->parent) break;
    cur = *rn->parent;
  }
  return d;
}

struct GpuKernelBase {
  const GpuKernelSpec &spec; const FnGraph &fg;
  bool hasImplicitOut = false, use2D = false;
  uint32_t globalAxisIdx = 0, localAxisIdx = 0;
  std::vector<std::string> varName; std::vector<bool> emitted, anchored;
  std::vector<std::optional<ArrayViewInfo>> views; std::vector<RegionId> pendingJoins;
  std::optional<std::string> error;

  explicit GpuKernelBase(const GpuKernelSpec &s) : spec(s), fg(s.body) {
    const size_t cap = fg.nodes.empty() ? 1u : (static_cast<size_t>(maxNodeId(fg)) + 1u);
    varName.resize(cap); emitted.assign(cap, false); anchored.assign(cap, false); views.resize(cap);
    for (const RegionNode &r : fg.regions) for (UOpId sid : r.stmts) if (sid < anchored.size()) anchored[sid] = true;
    hasImplicitOut = (fg.retTy.tag != TyTag::TUnit) &&
                     std::none_of(spec.params.begin(), spec.params.end(), [](const GpuKernelParam &p) { return p.isOutput; });
    uint32_t maxD = 0;
    for (const UOpNode &n : fg.nodes) if (n.op == Op::Range) maxD = std::max(maxD, rangeDepth(fg, n.home) + 1u);
    use2D = spec.usesTensorMma || (maxD >= 2u && !spec.usesWarpReduce);
  }

  bool fail(std::string msg) { error = std::move(msg); return false; }
  void bindVar(UOpId id, std::string nm) { if (id < varName.size()) { varName[id] = std::move(nm); emitted[id] = true; } }
  UOpId rootParamId(size_t slot) const {
    if (const RegionNode *rr = fg.findRegion(fg.root))
      for (UOpId pid : rr->params)
        if (const UOpNode *pn = fg.findNode(pid); pn && pn->arg.tag == ArgTag::ParamSlot && pn->arg.a == slot) return pid;
    return kNoUOp;
  }
  bool recordArrayView(const UOpNode &n, std::string srcName) {
    const uint32_t rk = n.arg.a;
    if (n.src.size() < 2u + static_cast<size_t>(rk) * 2u) return fail("array_view operand mismatch");
    ArrayViewInfo vi{n.src[0], n.src[1], {}};
    for (uint32_t k = 0; k < rk; ++k) vi.strides.push_back(n.src[2u + rk + k]);
    if (n.nodeId < views.size()) views[n.nodeId] = std::move(vi);
    bindVar(n.nodeId, std::move(srcName)); return true;
  }

  template <class EmitPureFn, class EmitStmtFn>
  bool emitStmtsSpan(RegionId rgnId, std::span<const UOpId> stmts, EmitPureFn &&emitPure, EmitStmtFn &&emitStmt) {
    auto flush = [&]() {
      for (bool prog = true; prog;) {
        prog = false;
        for (const UOpNode &n : fg.nodes) {
          if (n.home != rgnId || opRole(n.op) != OpRole::RolePure || (n.nodeId < emitted.size() && emitted[n.nodeId]) ||
              (n.nodeId < anchored.size() && anchored[n.nodeId])) continue;
          if (std::all_of(n.src.begin(), n.src.end(), [&](UOpId s) { return s < emitted.size() && emitted[s]; })) {
            if (!emitPure(n)) return false; prog = true;
          }
        }
      }
      return true;
    };
    if (!flush()) return false;
    for (UOpId sid : stmts) if (const UOpNode *sn = fg.findNode(sid); sn && (!emitStmt(*sn) || !flush())) return false;
    return true;
  }

  template <class F> void forEachRootParam(F &&fn) const {
    if (const RegionNode *r = fg.findRegion(fg.root))
      for (UOpId pid : r->params)
        if (const UOpNode *pn = fg.findNode(pid); pn && pn->arg.tag == ArgTag::ParamSlot && pn->arg.a < spec.params.size())
          fn(pid, spec.params[pn->arg.a]);
  }
  template <class F> void forEachHoistedLocalAlloc(F &&fn) const {
    for (const UOpNode &n : fg.nodes) {
      if (n.op != Op::Alloc || static_cast<AllocKind>(n.arg.sub) != AllocKind::Local) continue;
      int64_t cnt = 256;
      if (!n.src.empty()) if (auto c = constInt64(fg, n.src[0]); c && *c > 0) cnt = *c;
      fn(n, cnt);
    }
  }

  struct ParamGroups { std::vector<size_t> roBufs, iScalars, fScalars; std::optional<size_t> outBuf; };
  ParamGroups classifyParams() const {
    ParamGroups g;
    for (size_t i = 0; i < spec.params.size(); ++i) {
      const Ty &pt = spec.params[i].ty;
      if (pt.tag == TyTag::TArray || pt.tag == TyTag::TLArray) {
        if (spec.params[i].isOutput && !g.outBuf) g.outBuf = i; else g.roBufs.push_back(i);
      } else if (pt.tag == TyTag::TInt) g.iScalars.push_back(i);
      else if (isFloatTy(pt)) g.fScalars.push_back(i);
    }
    return g;
  }
  std::optional<size_t> paramSlotOf(UOpId cur) const {
    for (size_t s = 0; s <= fg.nodes.size(); ++s) {
      const UOpNode *n = fg.findNode(cur); if (!n) return std::nullopt;
      if (n->op == Op::Param && n->home == fg.root && n->arg.tag == ArgTag::ParamSlot) return n->arg.a;
      if (n->op == Op::ArrayView && !n->src.empty()) cur = n->src[0]; else return std::nullopt;
    }
    return std::nullopt;
  }
  struct WorkReds { const RegionNode *r = nullptr; UOpId rowsNd = kNoUOp, rowP = kNoUOp; std::vector<std::pair<const UOpNode *, size_t>> reds; };
  WorkReds findWorkReds() const {
    WorkReds w; const RegionNode *rootR = fg.findRegion(fg.root); if (!rootR) return w;
    auto gather = [&](const RegionNode *rn) {
      w.r = rn; w.reds.clear();
      for (size_t i = 0; i < rn->stmts.size(); ++i)
        if (const UOpNode *c = fg.findNode(rn->stmts[i]); c && c->op == Op::Reduce && c->src.size() >= 2u) w.reds.emplace_back(c, i);
    };
    gather(rootR);
    if (w.reds.empty()) for (UOpId sid : rootR->stmts)
      if (const UOpNode *rn = fg.findNode(sid); rn && rn->op == Op::Range && !rn->src.empty())
        if (const RegionNode *b = fg.findRegion(rn->arg.b); b && !b->params.empty()) { w.rowsNd = rn->src[0]; w.rowP = b->params[0]; gather(b); break; }
    return w;
  }

  std::optional<MmaMatch> matchMmaKernel() const {
    auto pg = classifyParams(); if (pg.roBufs.size() < 2u || !pg.outBuf) return std::nullopt;
    MmaMatch m; m.aIdx = pg.roBufs[0]; m.bIdx = pg.roBufs[1]; m.cIdx = *pg.outBuf; m.scalars = std::move(pg.iScalars);
    RegionId colRgn = kNoRegion; const UOpNode *redNd = nullptr;
    for (const UOpNode &n : fg.nodes) {
      if (n.op == Op::Range && !n.src.empty()) {
        const uint32_t d = rangeDepth(fg, n.home); const RegionNode *rb = fg.findRegion(n.arg.b);
        if (d == 0u && m.mNode == kNoUOp) { m.mNode = n.src[0]; if (rb && !rb->params.empty()) m.rowParam = rb->params[0]; }
        else if (d == 1u && m.nNode == kNoUOp) { m.nNode = n.src[0]; colRgn = n.arg.b; if (rb && !rb->params.empty()) m.colParam = rb->params[0]; }
      } else if (n.op == Op::Reduce && !n.src.empty() && !redNd) { m.kNode = n.src[0]; m.redNode = n.nodeId; redNd = &n; }
    }
    if (redNd) {
      std::vector<size_t> seen;
      for (const UOpNode &n : fg.nodes)
        if (n.home == redNd->arg.b && (n.op == Op::Load || n.op == Op::ArrayIndex) && !n.src.empty())
          if (auto sl = paramSlotOf(n.src[0]); sl && *sl != *pg.outBuf && std::find(seen.begin(), seen.end(), *sl) == seen.end()) seen.push_back(*sl);
      if (seen.size() >= 2u) { m.aIdx = seen[0]; m.bIdx = seen[1]; }
    }
    if (const RegionNode *cr = fg.findRegion(colRgn))
      for (UOpId sid : cr->stmts)
        if (const UOpNode *st = fg.findNode(sid); st && st->op == Op::Store && st->src.size() >= 3u && paramSlotOf(st->src[0]) == pg.outBuf) m.storeVal = st->src[2];
    if (m.redNode != kNoUOp && m.storeVal != kNoUOp && m.storeVal != m.redNode) {
      std::vector<uint8_t> st(varName.size(), 0u);
      for (std::vector<std::pair<UOpId, bool>> stk{{m.storeVal, false}}; !stk.empty();) {
        auto [u, exp] = stk.back(); stk.pop_back();
        if (u == m.redNode || u == m.rowParam || u == m.colParam || u >= st.size()) continue;
        const UOpNode *nd = fg.findNode(u); if (!nd || (nd->op == Op::Param && nd->home == fg.root)) continue;
        if (exp) { if (st[u] != 2u) { st[u] = 2u; m.epiNodes.push_back(u); } continue; }
        if (st[u] != 0u) continue;
        st[u] = 1u; stk.emplace_back(u, true);
        for (auto it = nd->src.rbegin(); it != nd->src.rend(); ++it) stk.emplace_back(*it, false);
      }
    }
    return m;
  }

  std::optional<OnlineNormMatch> matchOnlineNormKernel() const {
    auto pg = classifyParams(); auto w = findWorkReds();
    if (pg.roBufs.empty() || !pg.outBuf || !w.r || w.reds.size() != 2u) return std::nullopt;
    if (std::none_of(w.r->stmts.begin(), w.r->stmts.end(), [&](UOpId s) { auto *c = fg.findNode(s); return c && c->op == Op::Range; })) return std::nullopt;
    auto hasAlu = [&](RegionId rId, AluOp aop) {
      return std::any_of(fg.nodes.begin(), fg.nodes.end(), [&](const UOpNode &n) { return n.home == rId && n.op == Op::Alu && static_cast<AluOp>(n.arg.sub) == aop; });
    };
    const auto ac0 = static_cast<AcOp>(w.reds[0].first->arg.sub), ac1 = static_cast<AcOp>(w.reds[1].first->arg.sub);
    OnlineNormMatch nm; nm.hasRows = (w.rowsNd != kNoUOp); nm.inIdx = pg.roBufs[0]; nm.outIdx = *pg.outBuf;
    nm.rowsNode = w.rowsNd; nm.colsNode = w.reds[0].first->src[0];
    if (ac0 == AcOp::Max && ac1 == AcOp::Add && hasAlu(w.reds[1].first->arg.b, AluOp::Exp)) { nm.kind = NormKind::Softmax; return nm; }
    if (ac0 == AcOp::Add && ac1 == AcOp::Add && hasAlu(w.r->rgnId, AluOp::Sqrt)) {
      nm.kind = NormKind::LayerNorm;
      if (pg.roBufs.size() >= 3u) { nm.gammaIdx = pg.roBufs[1]; nm.betaIdx = pg.roBufs[2]; }
      if (!pg.fScalars.empty()) nm.epsIdx = pg.fScalars[0];
      else for (const UOpNode &n : fg.nodes)
        if (n.home == w.r->rgnId && n.op == Op::Const && n.arg.constVal.tag == ConstTag::F64)
          if (const double d = std::bit_cast<double>(n.arg.constVal.f64Bits); d > 0.0 && d < 0.1) { nm.epsLit = static_cast<float>(d); break; }
      return nm;
    }
    return std::nullopt;
  }

  std::optional<WarpReduceMatch> matchWarpReduceKernel() const {
    auto w = findWorkReds();
    if (!w.r || w.reds.size() != 1u) return std::nullopt;
    if (w.rowsNd != kNoUOp && std::any_of(w.r->stmts.begin(), w.r->stmts.end(), [&](UOpId s) { auto *c = fg.findNode(s); return c && c->op == Op::Range; }))
      return std::nullopt;
    const RegionNode *b = fg.findRegion(w.reds[0].first->arg.b);
    return (b && !b->params.empty()) ? std::optional(WarpReduceMatch{w.r, b, w.reds[0].first, w.reds[0].second, w.rowP, w.rowsNd}) : std::nullopt;
  }

  template <class EmitSpanFn, class OnRetFn>
  bool emitReduceReturn(RegionId bodyRgn, EmitSpanFn &&emitSpan, OnRetFn &&onRet) {
    const RegionNode *rn = fg.findRegion(bodyRgn);
    if (!rn) return fail("missing reduce body region");
    if (!emitSpan(bodyRgn, rn->stmts)) return false;
    const UOpNode *term = fg.findNode(rn->term);
    if (!term || term->op != Op::Return || term->src.empty()) return fail("reduce body must terminate with return value");
    onRet(term->src[0]); return true;
  }

  template <class MmaFn, class WarpFn, class GenFn, class WrapFn>
  Result<std::string> runKernel(const char *backend, MmaFn &&tryMma, WarpFn &&tryWarp, GenFn &&emitGen, WrapFn &&wrap) {
    if (!isFnGpuAdmissible(fg)) return std::unexpected("kernel '" + spec.name + "' failed GPU admissibility gate");
    if ((spec.usesTensorMma && tryMma()) || (spec.usesWarpReduce && tryWarp()))
      return error ? Result<std::string>(std::unexpected(*error)) : Result<std::string>(wrap());
    return emitGen() ? Result<std::string>(wrap()) : std::unexpected(error.value_or(std::string(backend) + " kernel emission failed"));
  }
};

template <class EmitterFn>
Result<std::pair<std::string, std::vector<std::string>>>
emitGpuKernels(const std::vector<GpuKernelSpec> &kernels, std::string src, EmitterFn &&emitOne) {
  std::vector<std::string> names; names.reserve(kernels.size());
  for (const GpuKernelSpec &k : kernels) {
    auto kSrc = emitOne(k); if (!kSrc) return std::unexpected(kSrc.error());
    src += *kSrc + "\n"; names.push_back(k.name);
  }
  return std::make_pair(std::move(src), std::move(names));
}

} // namespace idr::gpu

#endif // IDR_EMIT_GPU_COMMON_H
