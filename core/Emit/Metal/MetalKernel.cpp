// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// General Apple Metal Shading Language (MSL) kernel signature, structured
// region/statement emission, and emitMetal entrypoint.

#include "Emit/Metal/MetalInternal.h"

#include <algorithm>
#include <utility>

namespace idr {

namespace mtl {

void MetalKernelEmitter::emitSignature(bool includeGridSize) {
  if (fnUsesF64(fg)) line(0, "// Note: Metal GPUs have no hardware fp64; f64 lowers to float.");
  out += "kernel void " + spec.name + "(\n";
  uint32_t bufIdx = 0;
  std::vector<std::string> args;
  for (const GpuKernelParam &p : spec.params) {
    const bool isBuf = (p.ty.tag == TyTag::TArray || p.ty.tag == TyTag::TLArray);
    args.push_back((isBuf ? (p.isOutput ? "device " : "device const ") : "constant ") +
                   std::string(mslTyInfo(p.ty).name) + (isBuf ? "* " : "& ") + p.name +
                   " [[buffer(" + std::to_string(bufIdx++) + ")]]");
  }
  if (hasImplicitOut)
    args.push_back("device " + std::string(mslTyInfo(fg.retTy).name) + "* out_result [[buffer(" + std::to_string(bufIdx++) + ")]]");
  static constexpr std::pair<const char *, const char *> kCoords[] = {
      {"gid", "thread_position_in_grid"}, {"lid", "thread_position_in_threadgroup"},
      {"tgid", "threadgroup_position_in_grid"}, {"tg_size", "threads_per_threadgroup"},
      {"grid_size", "threads_per_grid"},
  };
  const std::string sfx = use2D ? "2" : "";
  for (size_t i = 0; i < (includeGridSize ? 5u : 4u); ++i)
    args.push_back("uint" + sfx + " " + kCoords[i].first + sfx + " [[" + kCoords[i].second + "]]");
  args.push_back("uint simd_lane [[thread_index_in_simdgroup]]");
  args.push_back("uint simd_id [[simdgroup_index_in_threadgroup]]");
  for (size_t i = 0; i < args.size(); ++i) out += "    " + args[i] + (i + 1u < args.size() ? ",\n" : ") {\n");
}

void MetalKernelEmitter::emitHoistedLocalAllocs() {
  forEachHoistedLocalAlloc([&](const UOpNode &n, int64_t cnt) {
    const std::string sn = "s" + std::to_string(n.nodeId);
    line(1, "threadgroup " + std::string(mslTyInfo(n.ty).name) + " " + sn + "[" + std::to_string(cnt) + "];");
    bindVar(n.nodeId, sn);
  });
}

void MetalKernelEmitter::bindRootParams() {
  forEachRootParam([&](UOpId pid, const GpuKernelParam &p) { bindVar(pid, p.name); });
}

bool MetalKernelEmitter::emitReduceBodyStep(RegionId bodyRgn, uint32_t indent, const std::string &accVar, AcOp ac) {
  return emitReduceReturn(
      bodyRgn, [&](RegionId r, std::span<const UOpId> s) { return emitStmtsSpan(r, s, indent); },
      [&](UOpId retId) { line(indent, accVar + " = " + mslCombine(ac, accVar, nameOf(retId)) + ";"); });
}

bool MetalKernelEmitter::emitStmt(const UOpNode &n, uint32_t indent) {
  if (opRole(n.op) == OpRole::RolePure) return emitPureNode(n, indent);
  switch (n.op) {
  case Op::Alloc: return true;
  case Op::Barrier: line(indent, "threadgroup_barrier(mem_flags::mem_threadgroup);"); return true;
  case Op::Load: {
    if (n.src.size() < 2u) return fail("load expects (buf, idx)");
    const std::string vn = "v" + std::to_string(n.nodeId);
    line(indent, "const " + std::string(mslTyInfo(n.ty).name) + " " + vn + " = " + nameOf(n.src[0]) + "[" + nameOf(n.src[1]) + "];");
    bindVar(n.nodeId, vn); return true;
  }
  case Op::Store:
    if (n.src.size() < 3u) return fail("store expects (buf, idx, val)");
    line(indent, nameOf(n.src[0]) + "[" + nameOf(n.src[1]) + "] = " + nameOf(n.src[2]) + ";"); return true;
  case Op::Range: {
    const RegionNode *body = fg.findRegion(n.arg.b);
    if (n.src.empty() || !body || body->params.empty()) return fail("malformed range node");
    const std::string iv = "v" + std::to_string(body->params[0]), ext = nameOf(n.src[0]);
    const auto ax = static_cast<AxisKind>(n.arg.sub);
    bindVar(body->params[0], iv);
    if (ax == AxisKind::Global || ax == AxisKind::Local || ax == AxisKind::Warp) {
      const std::string coord =
          ax == AxisKind::Global ? (use2D ? (globalAxisIdx++ == 0u ? "long(gid2.y)" : "long(gid2.x)") : "long(gid)")
          : ax == AxisKind::Local ? (use2D ? (localAxisIdx++ == 0u ? "long(lid2.y)" : "long(lid2.x)") : "long(lid)") : "long(simd_lane)";
      line(indent, "const long " + iv + " = " + coord + ";"); line(indent, "if (" + iv + " < " + ext + ") {");
    } else {
      if (ax == AxisKind::Unroll) line(indent, "#pragma unroll");
      line(indent, "for (long " + iv + " = 0l; " + iv + " < " + ext + "; ++" + iv + ") {");
    }
    if (!emitRegion(body->rgnId, indent + 1u, std::nullopt)) return false;
    line(indent, "}"); return true;
  }
  case Op::Reduce: {
    const RegionNode *body = fg.findRegion(n.arg.b);
    if (n.src.size() < 2u || !body || body->params.empty()) return fail("malformed reduce node");
    const std::string av = "v" + std::to_string(n.nodeId), iv = "v" + std::to_string(body->params[0]);
    bindVar(body->params[0], iv);
    line(indent, std::string(mslTyInfo(n.ty).name) + " " + av + " = " + nameOf(n.src[1]) + ";");
    line(indent, "for (long " + iv + " = 0l; " + iv + " < " + nameOf(n.src[0]) + "; ++" + iv + ") {");
    if (!emitReduceBodyStep(body->rgnId, indent + 1u, av, static_cast<AcOp>(n.arg.sub))) return false;
    line(indent, "}"); bindVar(n.nodeId, av); return true;
  }
  case Op::Join: case Op::Loop: {
    const RegionNode *sr = fg.findRegion(n.arg.b);
    if (!sr) return fail("join/loop missing region");
    for (size_t i = 0; i < sr->params.size(); ++i) {
      const UOpNode *pn = fg.findNode(sr->params[i]);
      if (!pn) continue;
      const MslTyInfo pi = mslTyInfo(pn->ty);
      const std::string pnm = "v" + std::to_string(sr->params[i]);
      line(indent, std::string(pi.name) + " " + pnm + " = " +
                       ((n.op == Op::Loop && i < n.src.size()) ? nameOf(n.src[i]) : std::string(pi.zeroLit)) + ";");
      bindVar(sr->params[i], pnm);
    }
    if (n.op == Op::Join) pendingJoins.push_back(sr->rgnId);
    return true;
  }
  default: return fail("unsupported statement op in Metal kernel: " + std::string(opName(n.op)));
  }
}

bool MetalKernelEmitter::emitRegion(RegionId rgnId, uint32_t indent, std::optional<RegionId> activeLoop) {
  const RegionNode *rn = fg.findRegion(rgnId);
  if (!rn) return fail("missing region");
  const size_t joinMark = pendingJoins.size();
  if (!emitStmtsSpan(rgnId, rn->stmts, indent)) return false;
  const UOpNode *term = fg.findNode(rn->term);
  if (!term) return fail("missing terminator");
  switch (term->op) {
  case Op::Return:
    if (rn->kind == RegionKind::FnBody) {
      if (hasImplicitOut && !term->src.empty())
        line(indent, "if " + std::string(use2D ? "(gid2.x == 0u && gid2.y == 0u)" : "(gid == 0u)") +
                         " { out_result[0] = " + nameOf(term->src[0]) + "; }");
      line(indent, "return;");
    }
    break;
  case Op::Unreachable: line(indent, "return;"); break;
  case Op::Switch:
    if (term->src.empty()) return fail("switch missing scrutinee");
    line(indent, "switch (" + nameOf(term->src[0]) + ") {");
    for (const SwitchArm &arm : term->arg.switchArms) {
      line(indent, "case " + arm.key.toDecimal() + ": {");
      if (!emitRegion(arm.target, indent + 1u, activeLoop)) return false;
      line(indent, "} break;");
    }
    line(indent, "default: {");
    if (!emitRegion(term->arg.b, indent + 1u, activeLoop)) return false;
    lines(indent, {"} break;", "}"});
    break;
  case Op::Jump: {
    const RegionId targetR = term->arg.b;
    const RegionNode *tr = fg.findRegion(targetR);
    if (!tr) return fail("jump to missing region");
    if (tr->kind == RegionKind::Loop) {
      if (activeLoop && *activeLoop == targetR) {
        for (size_t i = 0; i < tr->params.size() && i < term->src.size(); ++i) {
          const UOpNode *pn = fg.findNode(tr->params[i]);
          line(indent, "const " + std::string(mslTyInfo(pn ? pn->ty : Ty::i64()).name) + " _n" + std::to_string(i) + " = " + nameOf(term->src[i]) + ";");
        }
        for (size_t i = 0; i < tr->params.size() && i < term->src.size(); ++i) line(indent, nameOf(tr->params[i]) + " = _n" + std::to_string(i) + ";");
        line(indent, "continue;");
      } else {
        line(indent, "for (;;) {");
        if (!emitRegion(targetR, indent + 1u, targetR)) return false;
        lines(indent, {"break;", "}"});
      }
    } else if (tr->kind == RegionKind::Join) {
      for (size_t i = 0; i < tr->params.size() && i < term->src.size(); ++i) line(indent, nameOf(tr->params[i]) + " = " + nameOf(term->src[i]) + ";");
      line(indent, "goto join_r" + std::to_string(targetR) + ";");
    } else return fail("invalid jump target region kind");
    break;
  }
  default: return fail("unsupported terminator in Metal kernel: " + std::string(opName(term->op)));
  }
  while (pendingJoins.size() > joinMark) {
    const RegionId jid = pendingJoins.back(); pendingJoins.pop_back();
    line(indent, "join_r" + std::to_string(jid) + ": {");
    if (!emitRegion(jid, indent + 1u, activeLoop)) return false;
    line(indent, "}");
  }
  return true;
}

Result<std::string> MetalKernelEmitter::run() {
  return runKernel(
      "Metal", [&] { return tryEmitTensorMmaKernel(); }, [&] { return tryEmitWarpReduceKernel(); },
      [&] {
        emitSignature(false); emitHoistedLocalAllocs(); bindRootParams();
        if (!emitRegion(fg.root, 1u, std::nullopt)) return false;
        line(0, "}"); return true;
      },
      [&] { return out; });
}

} // namespace mtl

Result<MetalEmitResult> emitMetal(const UIRModule &, const std::vector<GpuKernelSpec> &kernels, const HwTarget &target) {
  std::string hdr = "// Generated by idris-llvm Metal backend (" + std::string(target.name) +
                    ", warp=" + std::to_string(target.warpWidth) + ")\n"
                    "#include <metal_stdlib>\n#include <metal_simdgroup>\n"
                    "#include <metal_simdgroup_matrix>\nusing namespace metal;\n\n";
  auto res = gpu::emitGpuKernels(kernels, std::move(hdr), [](const GpuKernelSpec &k) { return mtl::MetalKernelEmitter(k).run(); });
  if (!res) return std::unexpected(res.error());
  return MetalEmitResult{std::move(res->first), std::move(res->second)};
}

} // namespace idr
