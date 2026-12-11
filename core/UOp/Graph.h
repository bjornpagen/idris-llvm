// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Arena structs: Loc, ConstVal, ArgPayload, UOpNode, RegionNode, FnGraph, UIRModule.
#ifndef IDR_UOP_GRAPH_H
#define IDR_UOP_GRAPH_H

#include "UOp/Types.h"

#include <bit>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace idr {

struct Loc {
  std::string file;
  uint32_t line = 0;
  uint32_t col = 0;
  bool operator==(const Loc &) const = default;
};

enum class ConstTag : uint8_t {
  Unit = 0, Bool = 1, Bits = 2, F64 = 3, Char = 4,
  Big = 5, Str = 6, Atom = 7, EmptyBuilder = 8, NullToken = 9,
};

struct ConstVal {
  ConstTag tag = ConstTag::Unit;
  bool boolVal = false;
  Width width = Width::W64;
  Signedness sign = Signedness::Signed;
  uint64_t f64Bits = 0;
  uint32_t charVal = 0;
  BigIntVal intVal = {};
  std::string strVal = {};
  uint32_t sumId = 0;
  uint32_t ctorId = 0;

  bool operator==(const ConstVal &) const = default;

  static ConstVal unit() { return {}; }
  static ConstVal boolean(bool b) { return {.tag = ConstTag::Bool, .boolVal = b}; }
  static ConstVal bits(Width w, Signedness s, int64_t v);
  static ConstVal bitsU(Width w, uint64_t v) { return bits(w, Signedness::Unsigned, static_cast<int64_t>(v)); }
  static ConstVal f64FromBits(uint64_t b) { return {.tag = ConstTag::F64, .f64Bits = b}; }
  static ConstVal f64(double d) { return f64FromBits(std::bit_cast<uint64_t>(d)); }
  static ConstVal ch(uint32_t cp) { return {.tag = ConstTag::Char, .charVal = cp}; }
  static ConstVal big(BigIntVal v);
  static ConstVal str(std::string s) { return {.tag = ConstTag::Str, .strVal = std::move(s)}; }
  static ConstVal atom(uint32_t sid, uint32_t cid) { return {.tag = ConstTag::Atom, .sumId = sid, .ctorId = cid}; }
  static ConstVal emptyBuilder() { return {.tag = ConstTag::EmptyBuilder}; }
  static ConstVal nullToken() { return {.tag = ConstTag::NullToken}; }
  Ty typeOf() const;
};

enum class ArgTag : uint8_t {
  None = 0, Const = 1, ParamSlot = 2, Alu = 3, Cast = 4, Guard = 5,
  Crash = 6, Unreachable = 7, Call = 8, ExtSym = 9, Region = 10,
  Jump = 11, Switch = 12, Wait = 13, Con = 14, Field = 15,
  Lambda = 16, MemoDelay = 17, MemoForce = 18, ArrayBuild = 19, ArrayView = 20,
  Range = 21, Reduce = 22, Alloc = 23, Load = 24, Store = 25,
  ArrayUpdate = 26, Drop = 27, Reuse = 28, Hole = 29, Frame = 30,
};

struct SwitchArm {
  BigIntVal key;
  RegionId target = kNoRegion;
  bool operator==(const SwitchArm &) const = default;
};

struct ArgPayload {
  ArgTag tag = ArgTag::None;
  ConstVal constVal = {};
  uint32_t a = 0;
  uint32_t b = 0;
  uint32_t c = 0;
  uint64_t mask = 0;
  bool flag = false;
  uint8_t sub = 0;
  uint8_t sub2 = 0;
  std::string name = {};
  Loc loc = {};
  std::vector<SwitchArm> switchArms = {};

  bool operator==(const ArgPayload &) const = default;

  template <class E> static constexpr uint8_t u8(E e) { return static_cast<uint8_t>(e); }
  static ArgPayload mk(ArgTag t, uint32_t a = 0, uint32_t b = 0, uint32_t c = 0, uint8_t s = 0, uint64_t m = 0) {
    return {.tag = t, .a = a, .b = b, .c = c, .mask = m, .sub = s};
  }
  static ArgPayload none() { return {}; }
  static ArgPayload makeConst(ConstVal cv) { return {.tag = ArgTag::Const, .constVal = std::move(cv)}; }
  static ArgPayload makeParamSlot(uint32_t slot, OwnershipMode m) { return mk(ArgTag::ParamSlot, slot, 0, 0, u8(m)); }
  static ArgPayload makeAlu(AluOp op) { return mk(ArgTag::Alu, 0, 0, 0, u8(op)); }
  static ArgPayload makeCast(CastOp op) { return mk(ArgTag::Cast, 0, 0, 0, u8(op)); }
  static ArgPayload makeGuard(GuardKind gk, CrashCause cc, Loc l = {}) {
    return {.tag = ArgTag::Guard, .sub = u8(gk), .sub2 = u8(cc), .loc = std::move(l)};
  }
  static ArgPayload makeCrash(CrashCause cc, Loc l = {}) { return {.tag = ArgTag::Crash, .sub2 = u8(cc), .loc = std::move(l)}; }
  static ArgPayload makeUnreachable(bool tr) { return {.tag = ArgTag::Unreachable, .flag = tr}; }
  static ArgPayload makeCall(uint32_t idx, std::string nm) { return {.tag = ArgTag::Call, .a = idx, .name = std::move(nm)}; }
  static ArgPayload makeExtSym(uint32_t id, std::string nm) { return {.tag = ArgTag::ExtSym, .a = id, .name = std::move(nm)}; }
  static ArgPayload makeRegion(RegionId r) { return mk(ArgTag::Region, 0, r); }
  static ArgPayload makeJump(RegionId r) { return mk(ArgTag::Jump, 0, r); }
  static ArgPayload makeSwitch(std::vector<SwitchArm> arms, RegionId d) {
    return {.tag = ArgTag::Switch, .b = d, .switchArms = std::move(arms)};
  }
  static ArgPayload makeWait(RegionId resR, RegionId canR) { return mk(ArgTag::Wait, 0, resR, canR); }
  static ArgPayload makeCon(uint32_t sid, uint32_t cid, uint64_t hm = 0) { return mk(ArgTag::Con, sid, cid, 0, 0, hm); }
  static ArgPayload makeField(uint32_t sid, uint32_t cid, uint32_t fi) { return mk(ArgTag::Field, sid, cid, fi); }
  static ArgPayload makeLambda(uint32_t cid, RegionId r) { return mk(ArgTag::Lambda, cid, r); }
  static ArgPayload makeMemoDelay(bool caf, RegionId r) { return {.tag = ArgTag::MemoDelay, .b = r, .flag = caf}; }
  static ArgPayload makeMemoForce(MemoMode m, Loc l = {}) { return {.tag = ArgTag::MemoForce, .sub = u8(m), .loc = std::move(l)}; }
  static ArgPayload makeArrayBuild(uint32_t rk, RegionId r) { return mk(ArgTag::ArrayBuild, rk, r); }
  static ArgPayload makeArrayView(uint32_t rk) { return mk(ArgTag::ArrayView, rk); }
  static ArgPayload makeRange(AxisKind ax, RegionId r) { return mk(ArgTag::Range, 0, r, 0, u8(ax)); }
  static ArgPayload makeReduce(AcOp ac, RegionId r) { return mk(ArgTag::Reduce, 0, r, 0, u8(ac)); }
  static ArgPayload makeAlloc(AllocKind ak) { return mk(ArgTag::Alloc, 0, 0, 0, u8(ak)); }
  static ArgPayload makeLoad(LoadMode lm) { return mk(ArgTag::Load, 0, 0, 0, u8(lm)); }
  static ArgPayload makeStore(StoreMode sm) { return mk(ArgTag::Store, 0, 0, 0, u8(sm)); }
  static ArgPayload makeArrayUpdate(RegionId r) { return mk(ArgTag::ArrayUpdate, 0, r); }
  static ArgPayload makeDrop(DropKind dk) { return mk(ArgTag::Drop, 0, 0, 0, u8(dk)); }
  static ArgPayload makeReuse(uint32_t sid, uint32_t cid, uint64_t um = 0) { return mk(ArgTag::Reuse, sid, cid, 0, 0, um); }
  static ArgPayload makeHole(HoleKind hk, uint32_t fi = 0) { return mk(ArgTag::Hole, fi, 0, 0, u8(hk)); }
  static ArgPayload makeFrame(FrameKind fk, uint32_t n) { return mk(ArgTag::Frame, n, 0, 0, u8(fk)); }
};

struct UOpNode {
  UOpId nodeId = 0;
  Op op = Op::Const;
  uint16_t flags = 0;
  Ty ty;
  RegionId home = 0;
  std::vector<UOpId> src;
  ArgPayload arg;

  bool operator==(const UOpNode &) const = default;
};

struct RegionNode {
  RegionId rgnId = 0;
  std::optional<RegionId> parent;
  RegionKind kind = RegionKind::FnBody;
  std::vector<UOpId> params;
  std::vector<UOpId> stmts;
  UOpId term = kNoUOp;

  bool operator==(const RegionNode &) const = default;
};

struct FnParam {
  Ty ty;
  OwnershipMode mode = OwnershipMode::Owned;
  bool operator==(const FnParam &) const = default;
};

struct FnGraph {
  std::string fnName;
  std::vector<FnParam> params;
  Ty retTy;
  RegionId root = 0;
  std::vector<UOpNode> nodes;
  std::vector<RegionNode> regions;

  bool operator==(const FnGraph &) const = default;

  const UOpNode *findNode(UOpId id) const;
  UOpNode *findNode(UOpId id);
  const RegionNode *findRegion(RegionId id) const;
  RegionNode *findRegion(RegionId id);
};

struct SumDecl {
  uint32_t sumId = 0;
  std::vector<std::vector<Ty>> ctors;
  bool hasInPlacePromise = false;
  bool operator==(const SumDecl &) const = default;
};

struct ForeignMeta {
  uint32_t foreignId = 0;
  bool hasDrop = true;
  bool isSend = false;
  bool operator==(const ForeignMeta &) const = default;
};

struct StaticCell {
  uint32_t staticId = 0;
  uint32_t sumId = 0;
  uint32_t ctorId = 0;
  std::vector<ConstVal> fields;
  std::vector<std::optional<uint32_t>> refFields;
};

struct UIRModule {
  std::string entryName;
  std::vector<SumDecl> sums;
  std::vector<ForeignMeta> foreigns;
  std::vector<StaticCell> staticCells;
  std::vector<FnGraph> fns;

  const SumDecl *findSum(uint32_t sumId) const;
  const FnGraph *findFn(std::string_view name) const;
  FnGraph *findFn(std::string_view name);
};

} // namespace idr

#endif // IDR_UOP_GRAPH_H
