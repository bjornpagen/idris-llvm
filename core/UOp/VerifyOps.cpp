// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Per-op arity, child-region, and typing verification for UOp nodes.

#include "UOp/Internal.h"

#include <algorithm>

namespace idr::detail {

namespace {

enum class AluSig : uint8_t { I1, B1, F1, SCh, UCh, IBl, FBl, I2, SI2, UI2, F2, N2, Eq2, IC2, FC2, F3 };
using AS = AluSig;
constexpr std::array<AluSig, 52> kAluSig = {{
    AS::I1, AS::I1, AS::B1, AS::F1, AS::F1, AS::F1, AS::F1, AS::F1, AS::F1, AS::F1, AS::F1,
    AS::F1, AS::F1, AS::F1, AS::F1, AS::F1, AS::SCh, AS::UCh, AS::IBl, AS::FBl,
    AS::I2, AS::I2, AS::I2, AS::UI2, AS::UI2, AS::SI2, AS::SI2, AS::F2, AS::F2, AS::F2, AS::F2, AS::F2,
    AS::I2, AS::I2, AS::I2, AS::SI2, AS::UI2, AS::SI2, AS::UI2, AS::Eq2, AS::Eq2,
    AS::IC2, AS::IC2, AS::IC2, AS::IC2, AS::FC2, AS::FC2, AS::FC2, AS::FC2, AS::N2, AS::N2, AS::F3,
}};

bool aluTypesOk(AluOp op, std::span<const Ty> s, const Ty &r) {
  const auto i = static_cast<size_t>(op);
  if (i >= kAluSig.size()) return false;
  const AluSig sig = kAluSig[i];
  const size_t arity = sig == AS::F3 ? 3u : (static_cast<uint8_t>(sig) >= static_cast<uint8_t>(AS::I2) ? 2u : 1u);
  if (s.size() != arity) return false;
  const bool isInt = s[0].tag == TyTag::TInt, isFlt = isFloatTy(s[0]);
  const bool eq = arity < 2u || (s[0] == s[1] && (arity < 3u || s[0] == s[2]));
  switch (sig) {
  case AS::I1: case AS::I2: return isInt && eq && r == s[0];
  case AS::SI2: case AS::UI2: return isInt && eq && r == s[0] && s[0].sign == (sig == AS::SI2 ? Signedness::Signed : Signedness::Unsigned);
  case AS::B1: return s[0].tag == TyTag::TBool && r.tag == TyTag::TBool;
  case AS::F1: case AS::F2: case AS::F3: return isFlt && eq && r == s[0];
  case AS::SCh: case AS::UCh: return isInt && r.tag == TyTag::TChar && s[0].sign == (sig == AS::SCh ? Signedness::Signed : Signedness::Unsigned);
  case AS::IBl: case AS::IC2: return isInt && eq && r.tag == TyTag::TBool;
  case AS::FBl: case AS::FC2: return isFlt && eq && r.tag == TyTag::TBool;
  case AS::N2: return (isFlt || isInt) && eq && r == s[0];
  case AS::Eq2: return r.tag == TyTag::TBool && eq && (isInt || s[0].tag == TyTag::TBool || s[0].tag == TyTag::TChar);
  }
  return false;
}

bool castTypesOk(CastOp op, const Ty &src, const Ty &dst) {
  const bool bothInt = dst.tag == TyTag::TInt && src.tag == TyTag::TInt;
  const bool bothFlt = isFloatTy(dst) && isFloatTy(src);
  switch (op) {
  case CastOp::Bitcast: return canBitcastTy(src, dst);
  case CastOp::ZExt: case CastOp::SExt: return bothInt && widthBits(src.width) < widthBits(dst.width);
  case CastOp::Trunc: return bothInt && widthBits(dst.width) < widthBits(src.width);
  case CastOp::SIToFP: case CastOp::UIToFP:
    return (dst.tag == TyTag::TF64 || dst.tag == TyTag::TF32) && src.tag == TyTag::TInt &&
           src.sign == (op == CastOp::SIToFP ? Signedness::Signed : Signedness::Unsigned);
  case CastOp::FPToSI: case CastOp::FPToUI:
    return dst.tag == TyTag::TInt && isFloatTy(src) &&
           dst.sign == (op == CastOp::FPToSI ? Signedness::Signed : Signedness::Unsigned);
  case CastOp::NumWiden: return (dst.tag == TyTag::TBig && src.tag == TyTag::TInt) || (bothFlt && floatRank(src) < floatRank(dst));
  case CastOp::NumNarrow: return (dst.tag == TyTag::TInt && src.tag == TyTag::TBig) || (bothFlt && floatRank(dst) < floatRank(src));
  }
  return false;
}

bool guardTypesOk(GuardKind gk, std::span<const Ty> s, const Ty &r) {
  static constexpr const char *kGuardSig[8] = {"I", "ll", "lll", "S", "F", "l", "Bll", "BB"};
  const auto idx = static_cast<size_t>(gk);
  if (idx >= 8u) return false;
  const std::string_view pat = kGuardSig[idx];
  if (s.size() != pat.size()) return false;
  auto match = [&](char c, const Ty &t) {
    return c == 'I' ? t.tag == TyTag::TInt : c == 'l' ? t == Ty::i64() : c == 'S' ? t.tag == TyTag::TStr
         : c == 'F' ? t.tag == TyTag::TF64 : t.tag == TyTag::TBuffer;
  };
  for (size_t i = 0; i < pat.size(); ++i) if (!match(pat[i], s[i])) return false;
  return pat[0] == 'I' ? (r == s[0]) : match(pat[0], r);
}

bool extTyMatches(const Ty &actual, const Ty &expected) {
  if (actual == expected) return true;
  auto isH = [](const Ty &t) { return t == Ty::i64() || t.tag == TyTag::THandle; };
  auto isS = [](const Ty &t) { return t == Ty::i32() || t.tag == TyTag::TChar; };
  return (actual.tag == TyTag::TIOArray && expected.tag == TyTag::TIOArray &&
          expected.elems.size() == 1 && expected.elems[0].tag == TyTag::TUnit) ||
         (isH(actual) && isH(expected)) || (isS(actual) && isS(expected));
}

bool isMutOpOk(std::span<const Ty> tys, const Ty &valTy, size_t idxArity, size_t refArity,
               bool allowArr, bool allowBuf, bool rank1) {
  const Ty i64 = Ty::i64();
  if (tys.size() == idxArity && tys[1] == i64) {
    const Ty &ct = tys[0];
    if ((ct.tag == TyTag::TLArray && (!rank1 || ct.meta == 1)) ||
        (allowArr && ct.tag == TyTag::TArray) || ct.tag == TyTag::TIOArray) {
      return !ct.elems.empty() && valTy == ct.elems[0];
    }
    return allowBuf && ct.tag == TyTag::TBuffer && isUnboxedScalar(valTy);
  }
  return tys.size() == refArity && tys[0].tag == TyTag::TIORef && !tys[0].elems.empty() && valTy == tys[0].elems[0];
}

} // namespace

std::optional<std::string> verifyNodeTyping(const FnGraph &fg, const UIRModule *mod,
                                            const UOpNode &nd, std::span<const Ty> tys,
                                            const ExtSym *extSym,
                                            const std::unordered_map<RegionId, size_t> &rgnIdx) {
  auto checkChild = [&](RegionId par, RegionKind rk, RegionId ch) -> std::optional<std::string> {
    auto it = rgnIdx.find(ch);
    if (it == rgnIdx.end()) return "missing region r" + std::to_string(ch);
    const auto &rn = fg.regions[it->second];
    if (rn.parent != par || rn.kind != rk) return "bad child region r" + std::to_string(ch) + " under r" + std::to_string(par);
    return std::nullopt;
  };
  static constexpr std::pair<Op, RegionKind> kChildRgn[] = {
      {Op::Join, RegionKind::Join},         {Op::Loop, RegionKind::Loop},
      {Op::Lambda, RegionKind::Lambda},     {Op::MemoDelay, RegionKind::Memo},
      {Op::ArrayBuild, RegionKind::ArrayBody}, {Op::Range, RegionKind::RangeBody},
      {Op::Reduce, RegionKind::ReduceBody}, {Op::ArrayUpdate, RegionKind::UpdateBody},
  };
  for (const auto &[o, rk] : kChildRgn) {
    if (nd.op == o) { if (auto e = checkChild(nd.home, rk, nd.arg.b)) return e; break; }
  }

  const Ty i64 = Ty::i64();
  auto err = [&](std::string_view msg) { return "type error at v" + std::to_string(nd.nodeId) + ": " + std::string(msg); };
  auto allI64 = [&](std::span<const Ty> sp) { return std::all_of(sp.begin(), sp.end(), [&](const Ty &t) { return t == i64; }); };
  auto lookupCtor = [&](uint32_t sid, uint32_t cid) -> const std::vector<Ty> * {
    const SumDecl *sd = mod ? mod->findSum(sid) : nullptr;
    return (sd && cid < sd->ctors.size()) ? &sd->ctors[cid] : nullptr;
  };
  auto req = [&](bool cond, std::string_view msg) -> std::optional<std::string> {
    return cond ? std::nullopt : std::optional<std::string>(err(msg));
  };

  switch (nd.op) {
  case Op::Const:
    return req(tys.empty() && (nd.ty == nd.arg.constVal.typeOf() || (nd.arg.constVal.tag == ConstTag::F64 && isFloatTy(nd.ty))), "const type mismatch");
  case Op::Param: return req(tys.empty(), "param must take 0 srcs");
  case Op::Alu: return req(aluTypesOk(static_cast<AluOp>(nd.arg.sub), tys, nd.ty), "bad alu types");
  case Op::Cast: return req(tys.size() == 1 && castTypesOk(static_cast<CastOp>(nd.arg.sub), tys[0], nd.ty), "bad cast");
  case Op::Where: return req(tys.size() == 3 && tys[0].tag == TyTag::TBool && tys[1] == tys[2] && nd.ty == tys[1], "where expects (bool, a, a)");
  case Op::Guard: return req(guardTypesOk(static_cast<GuardKind>(nd.arg.sub), tys, nd.ty), "bad guard types");
  case Op::Switch: {
    if (tys.size() != 1 || !isScrutTy(tys[0])) return err("switch scrutinee must be int/bool/char");
    std::vector<const BigIntVal *> keys;
    for (const auto &arm : nd.arg.switchArms) {
      keys.push_back(&arm.key);
      if (auto e = checkChild(nd.home, RegionKind::SwitchArm, arm.target)) return e;
    }
    std::sort(keys.begin(), keys.end(), [](const BigIntVal *a, const BigIntVal *b) { return compareBig(*a, *b) < 0; });
    for (size_t i = 1; i < keys.size(); ++i) {
      if (compareBig(*keys[i - 1], *keys[i]) == 0) return "duplicate switch key " + keys[i]->toDecimal() + " at v" + std::to_string(nd.nodeId);
    }
    return checkChild(nd.home, RegionKind::SwitchArm, nd.arg.b);
  }
  case Op::Wait:
    if (tys.size() != 1 || tys[0].tag != TyTag::THandle) return err("wait expects handle");
    if (auto e = checkChild(nd.home, RegionKind::WaitResume, nd.arg.b)) return e;
    return checkChild(nd.home, RegionKind::WaitCancel, nd.arg.c);
  case Op::Con:
    if (nd.ty != Ty::sum(nd.arg.a)) return err("con return sum mismatch");
    if (mod) {
      const auto *allF = lookupCtor(nd.arg.a, nd.arg.b);
      if (!allF) return err("unknown sum/ctor in con");
      size_t ti = 0;
      for (size_t i = 0; i < allF->size(); ++i)
        if (i >= 64 || (nd.arg.mask & (uint64_t{1} << i)) == 0)
          if (ti >= tys.size() || tys[ti++] != (*allF)[i]) return err("con field types mismatch");
      return req(ti == tys.size(), "con field types mismatch");
    }
    return std::nullopt;
  case Op::Field:
    if (tys.size() != 1 || tys[0].tag != TyTag::TSum || tys[0].meta != nd.arg.a) return err("invalid field projection");
    if (mod) {
      const auto *allF = lookupCtor(nd.arg.a, nd.arg.b);
      return req(allF && nd.arg.c < allF->size() && nd.ty == (*allF)[nd.arg.c], "field projection type mismatch");
    }
    return std::nullopt;
  case Op::Tag: return req(tys.size() == 1 && tys[0].tag == TyTag::TSum && nd.ty == Ty::u32(), "tag expects sum -> u32");
  case Op::Apply: return req(!tys.empty() && tys[0].tag == TyTag::TClosure, "apply expects closure");
  case Op::MemoForce: return req(tys.size() == 1 && tys[0].tag == TyTag::TMemo && !tys[0].elems.empty() && nd.ty == tys[0].elems[0], "memo_force mismatch");
  case Op::ArrayBuild: return req(nd.ty.tag == TyTag::TArray && nd.ty.meta == nd.arg.a && tys.size() == nd.arg.a && allI64(tys), "array_build rank/extents mismatch");
  case Op::ArrayIndex: return req(!tys.empty() && tys[0].tag == TyTag::TArray && !tys[0].elems.empty() && tys.size() == size_t{tys[0].meta} + 1 && nd.ty == tys[0].elems[0] && allI64(tys.subspan(1)), "array_index rank/elem mismatch");
  case Op::ArrayView: return req(!tys.empty() && tys[0].tag == TyTag::TArray && !tys[0].elems.empty() && nd.ty.tag == TyTag::TArray && !nd.ty.elems.empty() && nd.ty.meta == nd.arg.a && nd.ty.elems[0] == tys[0].elems[0] && tys.size() == 2u + 2u * size_t{nd.arg.a} && allI64(tys.subspan(1)), "array_view rank/stride mismatch");
  case Op::Range: return req(tys.size() == 1 && tys[0] == i64, "range expects i64 extent");
  case Op::Reduce: return req(tys.size() == 2 && tys[0] == i64 && nd.ty == tys[1], "reduce expects (i64, acc)");
  case Op::Alloc: return req(tys.size() == 1 && tys[0] == i64, "alloc expects i64 count");
  case Op::Load: return req(isMutOpOk(tys, nd.ty, 2, 1, true, true, false), "invalid load target");
  case Op::Store: return req((tys.size() == 3 || tys.size() == 2) && isMutOpOk(tys, tys.back(), 3, 2, true, true, false), "invalid store target");
  case Op::Exchange: return req((tys.size() == 3 || tys.size() == 2) && nd.ty == tys.back() && isMutOpOk(tys, tys.back(), 3, 2, false, false, true), "exchange expects (larr/ioarr, i64, a) or (ioref, a)");
  case Op::Swap: return req(tys.size() == 3 && ((tys[0].tag == TyTag::TLArray && tys[0].meta == 1) || tys[0].tag == TyTag::TIOArray) && tys[1] == i64 && tys[2] == i64, "swap expects (larr/ioarr, i64, i64)");
  case Op::ArrayUpdate: return req(tys.size() == 2 && tys[0].tag == TyTag::TLArray && tys[0].meta == 1 && tys[1] == i64, "array_update expects (larr, i64)");
  case Op::StrConcat: return req(nd.ty.tag == TyTag::TStr, "str_concat must return str");
  case Op::StrWrite: return req(!tys.empty() && tys[0].tag == TyTag::TBuilder && nd.ty.tag == TyTag::TBuilder, "str_write expects builder");
  case Op::Dup: return req(tys.size() == 1, "dup expects 1 arg");
  case Op::Drop: {
    const auto dk = static_cast<DropKind>(nd.arg.sub);
    const bool tok = dk == DropKind::Token || dk == DropKind::MaybeToken;
    return req(tys.size() == 1 && (!tok || tys[0].tag == TyTag::TReuseTok), tok ? "drop token expects reuse_tok" : "drop expects 1 arg");
  }
  case Op::IsUnique: return req(tys.size() == 1 && nd.ty.tag == TyTag::TBool, "is_unique expects 1 arg -> bool");
  case Op::Reset: return req(tys.size() == 1 && tys[0].tag == TyTag::TSum && nd.ty.tag == TyTag::TReuseTok, "reset expects sum -> reuse_tok");
  case Op::Reuse:
    if (tys.empty() || tys[0].tag != TyTag::TReuseTok || nd.ty != Ty::sum(nd.arg.a)) return err("reuse expects (reuse_tok, fields...)");
    if (mod) {
      const auto *expF = lookupCtor(nd.arg.a, nd.arg.b);
      return req(expF && tys.size() == expF->size() + 1 && std::equal(expF->begin(), expF->end(), tys.begin() + 1), "reuse field types mismatch");
    }
    return std::nullopt;
  case Op::Hole:
    switch (static_cast<HoleKind>(nd.arg.sub)) {
    case HoleKind::Root: return req(tys.empty() && nd.ty.tag == TyTag::THolePtr, "hole.root mismatch");
    case HoleKind::Field: return req(tys.size() == 1 && tys[0].tag == TyTag::TSum && nd.ty.tag == TyTag::THolePtr, "hole.field mismatch");
    case HoleKind::Fill: return req(tys.size() == 2 && tys[0].tag == TyTag::THolePtr && !tys[0].elems.empty() && tys[0].elems[0] == tys[1] && nd.ty.tag == TyTag::TUnit, "hole.fill mismatch");
    case HoleKind::Take: return req(tys.size() == 1 && tys[0].tag == TyTag::THolePtr && !tys[0].elems.empty() && nd.ty == tys[0].elems[0], "hole.take mismatch");
    }
    return std::nullopt;
  case Op::Call: case Op::TailCall: case Op::ExtCall: {
    auto sigOk = [&](std::span<const FnParam> ps, const Ty &expRet, const Ty &actRet, auto &&eq) {
      if (tys.size() != ps.size() || !eq(actRet, expRet)) return false;
      for (size_t i = 0; i < tys.size(); ++i) if (!eq(tys[i], ps[i].ty)) return false;
      return true;
    };
    if (nd.op == Op::ExtCall) {
      return extSym ? req(sigOk(extSym->params, extSym->ret, nd.ty, extTyMatches),
                          "ext_call @" + std::string(extSym->name) + " signature mismatch") : std::nullopt;
    }
    const FnGraph *cal = mod ? mod->findFn(nd.arg.name) : nullptr;
    return cal ? req(sigOk(cal->params, cal->retTy, nd.op == Op::Call ? nd.ty : fg.retTy, std::equal_to<Ty>{}),
                     "call @" + nd.arg.name + " signature mismatch") : std::nullopt;
  }
  case Op::Return: return req(tys.size() <= 1, "return expects 0 or 1 val");
  default: return std::nullopt;
  }
}

} // namespace idr::detail
