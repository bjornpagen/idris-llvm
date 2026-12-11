// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Pure node algebraic simplification, scalar/guard DBM fact extraction, and
// boolean branch refinement helpers for Rewrite.cpp.

#include "Opt/RewriteInternal.h"

#include <utility>

namespace idr::rw {

bool fnWritesCallerMemory(const FnGraph &fg) {
  for (const auto &nd : fg.nodes) {
    if (nd.op == Op::ExtCall) {
      const ExtSym *sym = nd.arg.tag == ArgTag::ExtSym ? resolveExtSym(nd.arg) : nullptr;
      if (!sym || sym->mem == MemEffect::MemWrite || sym->writesRc) return true;
    } else if (nd.op != Op::Call && nd.op != Op::TailCall && (opWritesMemory(nd.op) || nd.op == Op::Apply)) return true;
  }
  return false;
}

void recordScalarFacts(const RewriteCtx &ctx, UOpId id, ZoneState &z) {
  if (id >= ctx.fg.nodes.size()) return;
  const auto &nd = ctx.fg.nodes[id];
  if (nd.op == Op::Const && nd.arg.tag == ArgTag::Const) {
    const auto &cv = nd.arg.constVal;
    if (cv.tag == ConstTag::Bits) {
      const uint64_t raw = rawBitsOf(cv); if (raw != 0) z.nonZero.insert(id);
      if (cv.sign == Signedness::Signed) z.addEqConst(id, toSigned(cv.width, raw));
      else if (raw <= static_cast<uint64_t>(ZoneState::kInf / 2)) z.addEqConst(id, static_cast<int64_t>(raw));
    } else if (cv.tag == ConstTag::Bool) z.addEqConst(id, cv.boolVal ? 1 : 0);
    else if (cv.tag == ConstTag::Char) z.addEqConst(id, static_cast<int64_t>(cv.charVal));
  } else if (nd.op == Op::Cast && nd.arg.tag == ArgTag::Cast && static_cast<CastOp>(nd.arg.sub) == CastOp::ZExt && nd.src.size() == 1) {
    const UOpId s0 = ctx.resolve(nd.src[0]);
    if (s0 < ctx.fg.nodes.size() && ctx.fg.nodes[s0].ty.tag == TyTag::TInt && widthBits(ctx.fg.nodes[s0].ty.width) <= 32) {
      z.addGeConst(id, 0); z.addLeConst(id, static_cast<int64_t>((uint64_t{1} << widthBits(ctx.fg.nodes[s0].ty.width)) - 1u));
    }
  }
}

std::optional<UOpId> trySimplifyPure(const RewriteCtx &ctx, UOpId pid, RegionId curR, ScopeStack &sc) {
  FnGraph &fg = ctx.fg; const auto &nd = fg.nodes[pid];
  auto foldRet = [&](UOpId v) { ++ctx.stats.folded; return std::optional<UOpId>(v); };
  auto foldC = [&](const Ty &ty, ConstVal cv) { ++ctx.stats.folded; return std::optional<UOpId>(ctx.emitConstIn(curR, sc, ty, std::move(cv))); };
  auto isUnaryAlu = [&](UOpId u, AluOp a) {
    return u < fg.nodes.size() && fg.nodes[u].op == Op::Alu && fg.nodes[u].arg.tag == ArgTag::Alu && static_cast<AluOp>(fg.nodes[u].arg.sub) == a && fg.nodes[u].src.size() == 1;
  };
  if (nd.op == Op::Alu && nd.arg.tag == ArgTag::Alu) {
    const auto aop = static_cast<AluOp>(nd.arg.sub);
    std::vector<ConstVal> cargs; bool allC = !nd.src.empty();
    for (UOpId s : nd.src) { if (const ConstVal *cv = ctx.getConst(s)) cargs.push_back(*cv); else { allC = false; break; } }
    if (allC) if (auto f = evalAluConst(aop, nd.ty, cargs)) return foldC(nd.ty, std::move(*f));
    if (nd.src.size() == 1u) {
      if ((aop == AluOp::Not || aop == AluOp::Neg || aop == AluOp::BitNot) && isUnaryAlu(nd.src[0], aop))
        return foldRet(ctx.resolve(fg.nodes[nd.src[0]].src[0]));
      if (aop == AluOp::Not && nd.src[0] < fg.nodes.size() && fg.nodes[nd.src[0]].op == Op::Alu &&
          fg.nodes[nd.src[0]].arg.tag == ArgTag::Alu && fg.nodes[nd.src[0]].src.size() == 2u) {
        if (const auto sub = static_cast<AluOp>(fg.nodes[nd.src[0]].arg.sub); sub == AluOp::Eq || sub == AluOp::Ne) {
          fg.nodes[pid].arg.sub = static_cast<uint8_t>(sub == AluOp::Eq ? AluOp::Ne : AluOp::Eq);
          fg.nodes[pid].src = fg.nodes[nd.src[0]].src; ++ctx.stats.folded;
        }
      }
      return std::nullopt;
    }
    if (nd.src.size() == 2u) {
      const UOpId x = nd.src[0], y = nd.src[1]; const ConstVal *cx = ctx.getConst(x), *cy = ctx.getConst(y);
      auto isZ = [](const ConstVal *c) { return c && c->tag == ConstTag::Bits && rawBitsOf(*c) == 0u; };
      auto is1 = [](const ConstVal *c) { return c && c->tag == ConstTag::Bits && rawBitsOf(*c) == 1u; };
      auto isA1 = [](const ConstVal *c) { return c && c->tag == ConstTag::Bits && rawBitsOf(*c) == widthMask(c->width); };
      auto mkZ = [&]() { return foldC(nd.ty, canonicalBits(nd.ty.width, nd.ty.sign, 0u)); };
      auto mkB = [&](bool b) { return foldC(Ty::boolean(), ConstVal::boolean(b)); };
      switch (aop) {
      case AluOp::Add: if (isZ(cy)) return foldRet(x); if (isZ(cx)) return foldRet(y); break;
      case AluOp::Sub: if (isZ(cy)) return foldRet(x); if (x == y) return mkZ(); break;
      case AluOp::Mul: if (is1(cy)) return foldRet(x); if (is1(cx)) return foldRet(y); if (isZ(cy) || isZ(cx)) return mkZ(); break;
      case AluOp::EuclidDiv: case AluOp::UDiv: if (is1(cy)) return foldRet(x); break;
      case AluOp::EuclidMod: case AluOp::URem: if (is1(cy)) return mkZ(); break;
      case AluOp::And: if (x == y || isA1(cy)) return foldRet(x); if (isA1(cx)) return foldRet(y); if (isZ(cy) || isZ(cx)) return mkZ(); break;
      case AluOp::Or: if (x == y || isZ(cy) || isA1(cx)) return foldRet(x); if (isZ(cx) || isA1(cy)) return foldRet(y); break;
      case AluOp::Xor: if (x == y) return mkZ(); if (isZ(cy)) return foldRet(x); if (isZ(cx)) return foldRet(y); break;
      case AluOp::ShlS: case AluOp::ShlU: case AluOp::ShrS: case AluOp::ShrU: if (isZ(cy)) return foldRet(x); break;
      case AluOp::Min: case AluOp::Max: if (x == y && nd.ty.tag == TyTag::TInt) return foldRet(x); break;
      case AluOp::Eq: case AluOp::SLe: case AluOp::ULe: if (x == y) return mkB(true); break;
      case AluOp::Ne: case AluOp::SLt: case AluOp::ULt: if (x == y) return mkB(false); break;
      default: break;
      }
    }
    return std::nullopt;
  }
  if (nd.op == Op::Cast && nd.arg.tag == ArgTag::Cast && nd.src.size() == 1u) {
    const auto cop = static_cast<CastOp>(nd.arg.sub); const UOpId s0 = nd.src[0];
    if ((cop == CastOp::Bitcast || cop == CastOp::SExt || cop == CastOp::ZExt || cop == CastOp::Trunc) && s0 < fg.nodes.size() && fg.nodes[s0].ty == nd.ty) return foldRet(s0);
    if (cop == CastOp::Trunc && s0 < fg.nodes.size() && fg.nodes[s0].op == Op::Cast && fg.nodes[s0].arg.tag == ArgTag::Cast && fg.nodes[s0].src.size() == 1u) {
      const auto in = static_cast<CastOp>(fg.nodes[s0].arg.sub); const UOpId x = ctx.resolve(fg.nodes[s0].src[0]);
      if ((in == CastOp::SExt || in == CastOp::ZExt) && x < fg.nodes.size() && fg.nodes[x].ty == nd.ty) return foldRet(x);
    }
    if (const ConstVal *cv = ctx.getConst(s0)) if (auto f = evalCastConst(cop, nd.ty, fg.nodes[s0].ty, *cv)) return foldC(nd.ty, std::move(*f));
  } else if (nd.op == Op::Where && nd.src.size() == 3u) {
    if (const ConstVal *cc = ctx.getConst(nd.src[0]); cc && cc->tag == ConstTag::Bool) return foldRet(cc->boolVal ? nd.src[1] : nd.src[2]);
    if (nd.src[1] == nd.src[2]) return foldRet(nd.src[1]);
    if (const ConstVal *ct = ctx.getConst(nd.src[1]), *cf = ctx.getConst(nd.src[2]);
        ct && cf && ct->tag == ConstTag::Bool && cf->tag == ConstTag::Bool && ct->boolVal && !cf->boolVal) return foldRet(nd.src[0]);
    if (isUnaryAlu(nd.src[0], AluOp::Not)) { fg.nodes[pid].src[0] = ctx.resolve(fg.nodes[nd.src[0]].src[0]); std::swap(fg.nodes[pid].src[1], fg.nodes[pid].src[2]); ++ctx.stats.folded; }
  } else if (nd.op == Op::Field && nd.arg.tag == ArgTag::Field && nd.src.size() == 1u) {
    if (const ConInfo *ci = sc.lookupCon(fg, nd.src[0]); ci && ci->sumId == nd.arg.a && ci->ctorId == nd.arg.b &&
        (nd.arg.c >= 64u || (ci->holeMask & (uint64_t{1} << nd.arg.c)) == 0u)) {
      uint32_t pk = 0u; for (uint32_t k = 0u; k < nd.arg.c; ++k) if (k >= 64u || (ci->holeMask & (uint64_t{1} << k)) == 0u) ++pk;
      if (pk < ci->fields.size()) return foldRet(ctx.resolve(ci->fields[pk]));
    }
  } else if (nd.op == Op::Tag && nd.src.size() == 1u) {
    if (const ConInfo *ci = sc.lookupCon(fg, nd.src[0])) return foldC(Ty::u32(), ConstVal::bitsU(Width::W32, ci->ctorId));
    if (nd.src[0] < fg.nodes.size() && fg.nodes[nd.src[0]].op == Op::Reuse && fg.nodes[nd.src[0]].arg.tag == ArgTag::Reuse)
      return foldC(Ty::u32(), ConstVal::bitsU(Width::W32, fg.nodes[nd.src[0]].arg.b));
    if (const ConstVal *cv = ctx.getConst(nd.src[0]); cv && cv->tag == ConstTag::Atom) return foldC(Ty::u32(), ConstVal::bitsU(Width::W32, cv->ctorId));
  }
  return std::nullopt;
}

bool checkGuardRedundant(const RewriteCtx &ctx, const UOpNode &nd, const ZoneState &z) {
  if (nd.arg.tag != ArgTag::Guard || nd.src.empty()) return false;
  auto constS = [&](UOpId u) -> std::optional<int64_t> { const ConstVal *c = ctx.getConst(u); return (c && c->tag == ConstTag::Bits) ? std::optional(toSigned(c->width, rawBitsOf(*c))) : std::nullopt; };
  switch (static_cast<GuardKind>(nd.arg.sub)) {
  case GuardKind::NonZero: { const ConstVal *cv = ctx.getConst(nd.src[0]); return (cv && cv->tag == ConstTag::Bits && rawBitsOf(*cv) != 0) || z.impliesNonZero(nd.src[0]); }
  case GuardKind::InBounds:
    if (nd.src.size() != 2u) return false;
    if (auto si = constS(nd.src[0]), sl = constS(nd.src[1]); si && sl && *si >= 0 && *si < *sl) return true;
    return z.impliesInBounds(nd.src[0], nd.src[1]);
  case GuardKind::InRange:
    if (nd.src.size() != 3u) return false;
    if (auto so = constS(nd.src[0]), sc = constS(nd.src[1]), ss = constS(nd.src[2]); so && sc && ss && *so >= 0 && *sc >= 0 && *so <= *ss && *sc <= *ss - *so) return true;
    return z.impliesInRange(nd.src[0], nd.src[1], nd.src[2]);
  case GuardKind::FitsByte: if (auto sx = constS(nd.src[0]); sx && *sx >= 0 && *sx < 256) return true; return z.impliesFitsByte(nd.src[0]);
  case GuardKind::Finite: { const ConstVal *cv = ctx.getConst(nd.src[0]); return cv && cv->tag == ConstTag::F64 && isFiniteF64Bits(cv->f64Bits); }
  case GuardKind::NonEmpty: { const ConstVal *cv = ctx.getConst(nd.src[0]); return cv && cv->tag == ConstTag::Str && !cv->strVal.empty(); }
  case GuardKind::HoldsString: case GuardKind::DistinctBuf: return false;
  }
  return false;
}

void recordGuardFacts(const UOpNode &nd, ZoneState &z) {
  if (nd.arg.tag != ArgTag::Guard || nd.src.empty()) return;
  switch (static_cast<GuardKind>(nd.arg.sub)) {
  case GuardKind::NonZero: z.nonZero.insert(nd.src[0]); break;
  case GuardKind::InBounds: if (nd.src.size() != 2u) return; z.addGeConst(nd.src[0], 0); z.addVarDiff(nd.src[0], nd.src[1], -1); break;
  case GuardKind::InRange: if (nd.src.size() != 3u) return; z.addGeConst(nd.src[0], 0); z.addGeConst(nd.src[1], 0); z.addVarDiff(nd.src[0], nd.src[2], 0); z.addVarDiff(nd.src[1], nd.src[2], 0); break;
  case GuardKind::FitsByte: z.addGeConst(nd.src[0], 0); z.addLeConst(nd.src[0], 255); break;
  default: return;
  }
  z.addAlias(nd.nodeId, nd.src[0]);
}

void refineBool(const RewriteCtx &ctx, UOpId scrut, bool val, ZoneState &z) {
  if (scrut >= ctx.fg.nodes.size()) return;
  const auto &sn = ctx.fg.nodes[scrut];
  if (sn.op != Op::Alu || sn.arg.tag != ArgTag::Alu) return;
  const auto aop = static_cast<AluOp>(sn.arg.sub);
  if (aop == AluOp::Not && sn.src.size() == 1u) { refineBool(ctx, ctx.resolve(sn.src[0]), !val, z); return; }
  if (sn.src.size() != 2u) return;
  const UOpId a = ctx.resolve(sn.src[0]), b = ctx.resolve(sn.src[1]);
  if (a >= ctx.fg.nodes.size() || b >= ctx.fg.nodes.size()) return;
  const bool bothS = ctx.fg.nodes[a].ty.tag == TyTag::TInt && ctx.fg.nodes[a].ty.sign == Signedness::Signed && ctx.fg.nodes[b].ty == ctx.fg.nodes[a].ty;
  auto isZ = [&](UOpId u) { const ConstVal *c = ctx.getConst(u); return c && c->tag == ConstTag::Bits && rawBitsOf(*c) == 0u; };
  switch (aop) {
  case AluOp::SLt: if (bothS) { if (val) z.addVarDiff(a, b, -1); else z.addVarDiff(b, a, 0); } break;
  case AluOp::SLe: if (bothS) { if (val) z.addVarDiff(a, b, 0); else z.addVarDiff(b, a, -1); } break;
  case AluOp::ULt:
    if (val && bothS) {
      auto ib = z.lookup(b); const ConstVal *cb = ctx.getConst(b);
      if ((ib && z.at(0, *ib) <= 0) || (cb && cb->tag == ConstTag::Bits && toSigned(cb->width, rawBitsOf(*cb)) >= 0)) { z.addGeConst(a, 0); z.addVarDiff(a, b, -1); }
    } break;
  case AluOp::Eq: case AluOp::Ne:
    if (val == (aop == AluOp::Eq)) z.addAlias(a, b);
    else { if (isZ(b)) z.nonZero.insert(a); if (isZ(a)) z.nonZero.insert(b); }
    break;
  default: break;
  }
}

} // namespace idr::rw
