// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Arena structs: Loc, ConstVal, ArgPayload, UOpNode, RegionNode, FnGraph, UIRModule.
#ifndef IDR_UOP_GRAPH_H
#define IDR_UOP_GRAPH_H

#include "UOp/Types.h"

#include <optional>
#include <string>
#include <string_view>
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
  BigIntVal intVal;
  std::string strVal;
  uint32_t sumId = 0;
  uint32_t ctorId = 0;

  bool operator==(const ConstVal &) const = default;

  static ConstVal unit();
  static ConstVal boolean(bool b);
  static ConstVal bits(Width w, Signedness s, int64_t v);
  static ConstVal bitsU(Width w, uint64_t v);
  static ConstVal f64FromBits(uint64_t b);
  static ConstVal f64(double d);
  static ConstVal ch(uint32_t cp);
  static ConstVal big(BigIntVal v);
  static ConstVal str(std::string s);
  static ConstVal atom(uint32_t sumId, uint32_t ctorId);
  static ConstVal emptyBuilder();
  static ConstVal nullToken();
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
  ConstVal constVal;
  uint32_t a = 0;
  uint32_t b = 0;
  uint32_t c = 0;
  uint64_t mask = 0;
  bool flag = false;
  uint8_t sub = 0;
  uint8_t sub2 = 0;
  std::string name;
  Loc loc;
  std::vector<SwitchArm> switchArms;

  bool operator==(const ArgPayload &) const = default;

  static ArgPayload none() { return ArgPayload{}; }
  static ArgPayload makeConst(ConstVal cv);
  static ArgPayload makeParamSlot(uint32_t slot, OwnershipMode mode);
  static ArgPayload makeAlu(AluOp op);
  static ArgPayload makeCast(CastOp op);
  static ArgPayload makeGuard(GuardKind gk, CrashCause cc, Loc l = {});
  static ArgPayload makeCrash(CrashCause cc, Loc l = {});
  static ArgPayload makeUnreachable(bool trusted);
  static ArgPayload makeCall(uint32_t fnIdx, std::string fnName);
  static ArgPayload makeExtSym(uint32_t symId, std::string symName);
  static ArgPayload makeRegion(RegionId r);
  static ArgPayload makeJump(RegionId r);
  static ArgPayload makeSwitch(std::vector<SwitchArm> arms, RegionId defRgn);
  static ArgPayload makeWait(RegionId resumeRgn, RegionId cancelRgn);
  static ArgPayload makeCon(uint32_t sumId, uint32_t ctorId, uint64_t holeMask = 0);
  static ArgPayload makeField(uint32_t sumId, uint32_t ctorId, uint32_t fieldIdx);
  static ArgPayload makeLambda(uint32_t closId, RegionId bodyRgn);
  static ArgPayload makeMemoDelay(bool isCaf, RegionId bodyRgn);
  static ArgPayload makeMemoForce(MemoMode m, Loc loc = {});
  static ArgPayload makeArrayBuild(uint32_t rank, RegionId bodyRgn);
  static ArgPayload makeArrayView(uint32_t rank);
  static ArgPayload makeRange(AxisKind ax, RegionId bodyRgn);
  static ArgPayload makeReduce(AcOp ac, RegionId bodyRgn);
  static ArgPayload makeAlloc(AllocKind ak);
  static ArgPayload makeLoad(LoadMode lm);
  static ArgPayload makeStore(StoreMode sm);
  static ArgPayload makeArrayUpdate(RegionId bodyRgn);
  static ArgPayload makeDrop(DropKind dk);
  static ArgPayload makeReuse(uint32_t sumId, uint32_t ctorId, uint64_t unchangedMask = 0);
  static ArgPayload makeHole(HoleKind hk, uint32_t fieldIdx = 0);
  static ArgPayload makeFrame(FrameKind fk, uint32_t bytesOrOff);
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
