// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Shared Rangeify GPU kernel utilities, pure-DAG scheduler, and MMA /
// warp-reduction matchers shared by Emit/Metal and Emit/PTX.
#ifndef IDR_EMIT_GPU_COMMON_H
#define IDR_EMIT_GPU_COMMON_H

#include "Arrays.h"
#include "UOp.h"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace idr::gpu {

struct ArrayViewInfo { UOpId base = kNoUOp, offset = kNoUOp; std::vector<UOpId> strides; };
struct MmaMatch { size_t aIdx = 0, bIdx = 0, cIdx = 0; std::vector<size_t> scalars; UOpId mNode = kNoUOp, nNode = kNoUOp, kNode = kNoUOp; };
struct WarpReduceMatch { const RegionNode *rootR = nullptr, *bodyR = nullptr; const UOpNode *redNd = nullptr; size_t redPos = 0; };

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
  const GpuKernelSpec &spec;
  const FnGraph &fg;
  bool hasImplicitOut = false, use2D = false;
  uint32_t globalAxisIdx = 0, localAxisIdx = 0;
  std::vector<std::string> varName;
  std::vector<bool> emitted, anchored;
  std::vector<std::optional<ArrayViewInfo>> views;
  std::vector<RegionId> pendingJoins;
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

  bool recordArrayView(const UOpNode &n, std::string srcName) {
    const uint32_t rk = n.arg.a;
    if (n.src.size() < 2u + static_cast<size_t>(rk) * 2u) return fail("array_view operand mismatch");
    ArrayViewInfo vi{n.src[0], n.src[1], {}};
    for (uint32_t k = 0; k < rk; ++k) vi.strides.push_back(n.src[2u + rk + k]);
    if (n.nodeId < views.size()) views[n.nodeId] = std::move(vi);
    bindVar(n.nodeId, std::move(srcName));
    return true;
  }

  template <class EmitPureFn, class EmitStmtFn>
  bool emitStmtsSpan(RegionId rgnId, std::span<const UOpId> stmts, EmitPureFn &&emitPure, EmitStmtFn &&emitStmt) {
    auto flush = [&]() {
      for (bool prog = true; prog;) {
        prog = false;
        for (const UOpNode &n : fg.nodes) {
          if (n.home != rgnId || opRole(n.op) != OpRole::RolePure) continue;
          if ((n.nodeId < emitted.size() && emitted[n.nodeId]) || (n.nodeId < anchored.size() && anchored[n.nodeId])) continue;
          if (std::all_of(n.src.begin(), n.src.end(), [&](UOpId s) { return s < emitted.size() && emitted[s]; })) {
            if (!emitPure(n)) return false;
            prog = true;
          }
        }
      }
      return true;
    };
    if (!flush()) return false;
    for (UOpId sid : stmts)
      if (const UOpNode *sn = fg.findNode(sid); sn && (!emitStmt(*sn) || !flush())) return false;
    return true;
  }

  template <class F> void forEachRootParam(F &&fn) const {
    if (const RegionNode *rootR = fg.findRegion(fg.root))
      for (UOpId pid : rootR->params)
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

  std::optional<MmaMatch> matchMmaKernel() const {
    std::vector<size_t> roBufs, scalars;
    std::optional<size_t> outBuf;
    for (size_t i = 0; i < spec.params.size(); ++i) {
      const Ty &pt = spec.params[i].ty;
      if (pt.tag == TyTag::TArray || pt.tag == TyTag::TLArray) {
        if (spec.params[i].isOutput && !outBuf) outBuf = i; else roBufs.push_back(i);
      } else if (pt.tag == TyTag::TInt) scalars.push_back(i);
    }
    if (roBufs.size() < 2u || !outBuf) return std::nullopt;
    MmaMatch m{roBufs[0], roBufs[1], *outBuf, std::move(scalars), kNoUOp, kNoUOp, kNoUOp};
    for (const UOpNode &n : fg.nodes) {
      if (n.op == Op::Range && !n.src.empty()) {
        const uint32_t d = rangeDepth(fg, n.home);
        if (d == 0u && m.mNode == kNoUOp) m.mNode = n.src[0];
        else if (d == 1u && m.nNode == kNoUOp) m.nNode = n.src[0];
      } else if (n.op == Op::Reduce && !n.src.empty() && m.kNode == kNoUOp) m.kNode = n.src[0];
    }
    return m;
  }

  std::optional<WarpReduceMatch> matchWarpReduceKernel() const {
    const RegionNode *rootR = fg.findRegion(fg.root);
    if (!rootR) return std::nullopt;
    for (size_t i = 0; i < rootR->stmts.size(); ++i) {
      const UOpNode *c = fg.findNode(rootR->stmts[i]);
      if (!c || c->op != Op::Reduce) continue;
      if (c->src.size() < 2u) return std::nullopt;
      const RegionNode *bodyR = fg.findRegion(c->arg.b);
      if (!bodyR || bodyR->params.empty()) return std::nullopt;
      return WarpReduceMatch{rootR, bodyR, c, i};
    }
    return std::nullopt;
  }

  template <class EmitSpanFn, class OnRetFn>
  bool emitReduceReturn(RegionId bodyRgn, EmitSpanFn &&emitSpan, OnRetFn &&onRet) {
    const RegionNode *rn = fg.findRegion(bodyRgn);
    if (!rn) return fail("missing reduce body region");
    if (!emitSpan(bodyRgn, rn->stmts)) return false;
    const UOpNode *term = fg.findNode(rn->term);
    if (!term || term->op != Op::Return || term->src.empty())
      return fail("reduce body must terminate with return value");
    onRet(term->src[0]);
    return true;
  }

  template <class MmaFn, class WarpFn, class GenFn, class WrapFn>
  Result<std::string> runKernel(const char *backend, MmaFn &&tryMma, WarpFn &&tryWarp, GenFn &&emitGen, WrapFn &&wrap) {
    if (!isFnGpuAdmissible(fg)) return std::unexpected("kernel '" + spec.name + "' failed GPU admissibility gate");
    if ((spec.usesTensorMma && tryMma()) || (spec.usesWarpReduce && tryWarp()))
      return error ? Result<std::string>(std::unexpected(*error)) : Result<std::string>(wrap());
    if (!emitGen()) return std::unexpected(error.value_or(std::string(backend) + " kernel emission failed"));
    return wrap();
  }
};

template <class EmitterFn>
Result<std::pair<std::string, std::vector<std::string>>>
emitGpuKernels(const std::vector<GpuKernelSpec> &kernels, std::string src, EmitterFn &&emitOne) {
  std::vector<std::string> names;
  names.reserve(kernels.size());
  for (const GpuKernelSpec &k : kernels) {
    auto kSrc = emitOne(k);
    if (!kSrc) return std::unexpected(kSrc.error());
    src += *kSrc + "\n"; names.push_back(k.name);
  }
  return std::make_pair(std::move(src), std::move(names));
}

} // namespace idr::gpu

#endif // IDR_EMIT_GPU_COMMON_H
