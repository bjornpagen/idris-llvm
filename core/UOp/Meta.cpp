// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Single-source op/ALU/enum metadata tables and typing predicates.

#include "UOp/Meta.h"

#include <array>

namespace idr {

namespace {

enum OpBit : uint8_t { kAl = 1u << 0, kRd = 1u << 1, kWr = 1u << 2, kEf = 1u << 3, kGp = 1u << 4 };
struct OpInfo { std::string_view name; OpRole role; ArgTag arg; Phase minP, maxP; uint8_t bits; };

constexpr Phase P0 = Phase::PreDefunc, P1 = Phase::PostDefunc, P4 = Phase::PostMemory, P5 = Phase::PostFrames;
constexpr OpRole rP = OpRole::RolePure, rA = OpRole::RoleParam, rS = OpRole::RoleStmt, rT = OpRole::RoleTerm;

constexpr std::array<OpInfo, kNumOps> kOpTable = {{
    {"const", rP, ArgTag::Const, P0, P5, kGp},              {"param", rA, ArgTag::ParamSlot, P0, P5, kGp},
    {"alu", rP, ArgTag::Alu, P0, P5, kGp},                  {"cast", rP, ArgTag::Cast, P0, P5, kGp},
    {"where", rP, ArgTag::None, P0, P5, kGp},               {"join", rS, ArgTag::Region, P0, P5, kEf | kGp},
    {"loop", rS, ArgTag::Region, P0, P5, kEf | kGp},        {"jump", rT, ArgTag::Jump, P0, P5, kEf | kGp},
    {"switch", rT, ArgTag::Switch, P0, P5, kEf | kGp},      {"return", rT, ArgTag::None, P0, P5, kEf | kGp},
    {"call", rS, ArgTag::Call, P0, P5, kRd | kWr | kEf},    {"tail_call", rT, ArgTag::Call, P0, P5, kRd | kWr | kEf},
    {"guard", rS, ArgTag::Guard, P0, P5, kEf},              {"crash", rT, ArgTag::Crash, P0, P5, kEf},
    {"unreachable", rT, ArgTag::Unreachable, P0, P5, kEf | kGp}, {"wait", rT, ArgTag::Wait, P0, P5, kEf},
    {"con", rS, ArgTag::Con, P0, P5, kAl | kEf},            {"field", rP, ArgTag::Field, P0, P5, 0u},
    {"tag", rP, ArgTag::None, P0, P5, 0u},                  {"lambda", rS, ArgTag::Lambda, P0, P0, kAl | kEf},
    {"apply", rS, ArgTag::None, P0, P0, kEf},               {"memo_delay", rS, ArgTag::MemoDelay, P0, P5, kAl | kEf},
    {"memo_force", rS, ArgTag::MemoForce, P0, P5, kRd | kWr | kEf}, {"array_build", rS, ArgTag::ArrayBuild, P0, P1, kAl | kEf},
    {"array_index", rP, ArgTag::None, P0, P5, kGp},         {"array_view", rP, ArgTag::ArrayView, P0, P5, kGp},
    {"range", rS, ArgTag::Range, P0, P5, kEf | kGp},        {"reduce", rS, ArgTag::Reduce, P0, P5, kEf | kGp},
    {"barrier", rS, ArgTag::None, P0, P5, kEf | kGp},       {"alloc", rS, ArgTag::Alloc, P0, P5, kAl | kEf | kGp},
    {"load", rS, ArgTag::Load, P0, P5, kRd | kEf | kGp},    {"store", rS, ArgTag::Store, P0, P5, kWr | kEf | kGp},
    {"exchange", rS, ArgTag::None, P0, P5, kRd | kWr | kEf},{"swap", rS, ArgTag::None, P0, P5, kRd | kWr | kEf},
    {"array_update", rS, ArgTag::ArrayUpdate, P0, P5, kRd | kWr | kEf}, {"str_concat", rS, ArgTag::None, P0, P5, kAl | kEf},
    {"str_write", rS, ArgTag::None, P0, P5, kAl | kWr | kEf},{"dup", rS, ArgTag::None, P4, P5, kWr | kEf},
    {"drop", rS, ArgTag::Drop, P4, P5, kWr | kEf},          {"is_unique", rS, ArgTag::None, P4, P5, kRd | kEf},
    {"reset", rS, ArgTag::None, P4, P5, kRd | kWr | kEf},   {"reuse", rS, ArgTag::Reuse, P4, P5, kAl | kWr | kEf},
    {"hole", rS, ArgTag::Hole, P0, P5, kAl | kRd | kWr | kEf}, {"frame_op", rS, ArgTag::Frame, P5, P5, kRd | kWr | kEf},
    {"ext_call", rS, ArgTag::ExtSym, P0, P5, kAl | kRd | kWr | kEf},
}};

enum class AluSig : uint8_t {
  I1, B1, F1, SCh, UCh, IBl, FBl, I2, SI2, UI2, F2, N2, Eq2, IC2, FC2, F3
};
struct AluInfo { std::string_view name; uint8_t arity; bool nz; AluSig sig; };

constexpr std::array<AluInfo, 52> kAluTable = {{
    {"neg", 1, false, AluSig::I1}, {"bitnot", 1, false, AluSig::I1}, {"not", 1, false, AluSig::B1},
    {"fneg", 1, false, AluSig::F1}, {"sqrt", 1, false, AluSig::F1}, {"sin", 1, false, AluSig::F1},
    {"cos", 1, false, AluSig::F1}, {"tan", 1, false, AluSig::F1}, {"asin", 1, false, AluSig::F1},
    {"acos", 1, false, AluSig::F1}, {"atan", 1, false, AluSig::F1}, {"exp", 1, false, AluSig::F1},
    {"log", 1, false, AluSig::F1}, {"floor", 1, false, AluSig::F1}, {"ceil", 1, false, AluSig::F1},
    {"recip", 1, false, AluSig::F1}, {"to_char_s", 1, false, AluSig::SCh}, {"to_char_u", 1, false, AluSig::UCh},
    {"minus_leads_s", 1, false, AluSig::IBl}, {"minus_leads_f", 1, false, AluSig::FBl},
    {"add", 2, false, AluSig::I2}, {"sub", 2, false, AluSig::I2}, {"mul", 2, false, AluSig::I2},
    {"udiv", 2, true, AluSig::UI2}, {"urem", 2, true, AluSig::UI2}, {"ediv", 2, true, AluSig::SI2},
    {"emod", 2, true, AluSig::SI2}, {"fadd", 2, false, AluSig::F2}, {"fsub", 2, false, AluSig::F2},
    {"fmul", 2, false, AluSig::F2}, {"fdiv", 2, false, AluSig::F2}, {"fpow", 2, false, AluSig::F2},
    {"and", 2, false, AluSig::I2}, {"or", 2, false, AluSig::I2}, {"xor", 2, false, AluSig::I2},
    {"shl_s", 2, false, AluSig::SI2}, {"shl_u", 2, false, AluSig::UI2}, {"shr_s", 2, false, AluSig::SI2},
    {"shr_u", 2, false, AluSig::UI2}, {"eq", 2, false, AluSig::Eq2}, {"ne", 2, false, AluSig::Eq2},
    {"slt", 2, false, AluSig::IC2}, {"sle", 2, false, AluSig::IC2}, {"ult", 2, false, AluSig::IC2},
    {"ule", 2, false, AluSig::IC2}, {"feq", 2, false, AluSig::FC2}, {"fne", 2, false, AluSig::FC2},
    {"flt", 2, false, AluSig::FC2}, {"fle", 2, false, AluSig::FC2}, {"min", 2, false, AluSig::N2},
    {"max", 2, false, AluSig::N2}, {"fma", 3, false, AluSig::F3},
}};

template <size_t N, class E>
std::string_view enumName(const std::array<std::string_view, N> &t, E e) {
  const auto i = static_cast<size_t>(e); return i < N ? t[i] : "invalid";
}

constexpr std::array<std::string_view, 10> kCastNames = {{"zext", "sext", "trunc", "sitofp", "uitofp", "fptosi", "fptoui", "bitcast", "num_widen", "num_narrow"}};
constexpr std::array<std::string_view, 8> kGuardNames = {{"nonzero", "in_bounds", "in_range", "nonempty", "finite", "fits_byte", "holds_str", "distinct_buf"}};
constexpr std::array<std::string_view, 13> kCrashNames = {{"division_by_zero", "index_out_of_bounds", "string_index_out_of_range", "head_of_empty_string", "tail_of_empty_string", "byte_range_outside_buffer", "non_finite_cast", "not_a_string", "no_clause_matched", "suspension_forced_itself", "exit_status_out_of_range", "premise_false", "user_message"}};
constexpr std::array<std::string_view, 2> kMemoNames = {{"shared", "consume"}};
constexpr std::array<std::string_view, 8> kAxisNames = {{"loop", "unroll", "upcast", "thread", "global", "local", "warp", "tensor"}};
constexpr std::array<std::string_view, 7> kAcNames = {{"add", "mul", "min", "max", "and", "or", "xor"}};
constexpr std::array<std::string_view, 7> kAllocNames = {{"heap_raw", "heap_obj", "buffer", "ioref", "ioarr", "arena", "local"}};
constexpr std::array<std::string_view, 3> kLoadNames = {{"borrow", "maybe_cell", "unaligned"}};
constexpr std::array<std::string_view, 2> kStoreNames = {{"raw", "unaligned"}};
constexpr std::array<std::string_view, 5> kDropNames = {{"full", "unique", "unshare", "token", "maybe_token"}};
constexpr std::array<std::string_view, 5> kFrameNames = {{"push", "top", "pop", "fload", "fstore"}};
constexpr std::array<std::string_view, 12> kRegionNames = {{"fn", "join", "loop", "arm", "lam", "memo", "arr", "range", "reduce", "upd", "resume", "cancel"}};
constexpr std::array<std::string_view, 3> kOwnershipNames = {{"borrow", "own", "uniq"}};

bool opBit(Op op, uint8_t b) { auto i = static_cast<size_t>(op); return i < kOpTable.size() && (kOpTable[i].bits & b) != 0u; }

} // namespace

std::string_view opName(Op op) { auto i = static_cast<size_t>(op); return i < kOpTable.size() ? kOpTable[i].name : "invalid"; }
std::string_view aluOpName(AluOp op) { auto i = static_cast<size_t>(op); return i < kAluTable.size() ? kAluTable[i].name : "invalid"; }
std::string_view castOpName(CastOp op) { return enumName(kCastNames, op); }
std::string_view guardKindName(GuardKind gk) { return enumName(kGuardNames, gk); }
std::string_view crashCauseName(CrashCause cc) { return enumName(kCrashNames, cc); }
std::string_view axisKindName(AxisKind ax) { return enumName(kAxisNames, ax); }
std::string_view acOpName(AcOp ac) { return enumName(kAcNames, ac); }
std::string_view regionKindName(RegionKind rk) { return enumName(kRegionNames, rk); }
std::string_view ownershipName(OwnershipMode m) { return enumName(kOwnershipNames, m); }
std::string_view memoModeName(MemoMode m) { return enumName(kMemoNames, m); }
std::string_view allocKindName(AllocKind ak) { return enumName(kAllocNames, ak); }
std::string_view loadModeName(LoadMode lm) { return enumName(kLoadNames, lm); }
std::string_view storeModeName(StoreMode sm) { return enumName(kStoreNames, sm); }
std::string_view dropKindName(DropKind dk) { return enumName(kDropNames, dk); }
std::string_view frameKindName(FrameKind fk) { return enumName(kFrameNames, fk); }

OpRole opRole(Op op) { auto i = static_cast<size_t>(op); return i < kOpTable.size() ? kOpTable[i].role : OpRole::RoleStmt; }
ArgTag opExpectedArg(Op op) { auto i = static_cast<size_t>(op); return i < kOpTable.size() ? kOpTable[i].arg : ArgTag::None; }
bool opCanHashCons(Op op) { return opRole(op) == OpRole::RolePure; }
bool opAllocates(Op op) { return opBit(op, kAl); }
bool opReadsMutable(Op op) { return opBit(op, kRd); }
bool opWritesMemory(Op op) { return opBit(op, kWr); }
bool opMayHaveEffect(Op op) { auto i = static_cast<size_t>(op); return i >= kOpTable.size() || (kOpTable[i].bits & kEf) != 0u; }
bool gpuOpAllowed(Op op) { return opBit(op, kGp); }
bool allowedInPhase(Phase ph, Op op) {
  auto i = static_cast<size_t>(op);
  return i < kOpTable.size() && static_cast<uint8_t>(kOpTable[i].minP) <= static_cast<uint8_t>(ph) &&
         static_cast<uint8_t>(ph) <= static_cast<uint8_t>(kOpTable[i].maxP);
}
uint32_t aluArity(AluOp op) { auto i = static_cast<size_t>(op); return i < kAluTable.size() ? kAluTable[i].arity : 2u; }
bool aluRequiresNonZero(AluOp op) { auto i = static_cast<size_t>(op); return i < kAluTable.size() && kAluTable[i].nz; }

bool aluTypesOk(AluOp op, std::span<const Ty> s, const Ty &r) {
  const auto i = static_cast<size_t>(op);
  if (i >= kAluTable.size() || s.size() != kAluTable[i].arity) return false;
  switch (kAluTable[i].sig) {
  case AluSig::I1: return s[0].tag == TyTag::TInt && r == s[0];
  case AluSig::B1: return s[0].tag == TyTag::TBool && r.tag == TyTag::TBool;
  case AluSig::F1: return isFloatTy(s[0]) && r == s[0];
  case AluSig::SCh: return s[0].tag == TyTag::TInt && s[0].sign == Signedness::Signed && r.tag == TyTag::TChar;
  case AluSig::UCh: return s[0].tag == TyTag::TInt && s[0].sign == Signedness::Unsigned && r.tag == TyTag::TChar;
  case AluSig::IBl: return s[0].tag == TyTag::TInt && r.tag == TyTag::TBool;
  case AluSig::FBl: return isFloatTy(s[0]) && r.tag == TyTag::TBool;
  case AluSig::I2: return s[0].tag == TyTag::TInt && s[0] == s[1] && r == s[0];
  case AluSig::SI2: return s[0].tag == TyTag::TInt && s[0].sign == Signedness::Signed && s[0] == s[1] && r == s[0];
  case AluSig::UI2: return s[0].tag == TyTag::TInt && s[0].sign == Signedness::Unsigned && s[0] == s[1] && r == s[0];
  case AluSig::F2: return isFloatTy(s[0]) && s[0] == s[1] && r == s[0];
  case AluSig::N2: return (isFloatTy(s[0]) || s[0].tag == TyTag::TInt) && s[0] == s[1] && r == s[0];
  case AluSig::Eq2: return r.tag == TyTag::TBool && s[0] == s[1] && (s[0].tag == TyTag::TInt || s[0].tag == TyTag::TBool || s[0].tag == TyTag::TChar);
  case AluSig::IC2: return s[0].tag == TyTag::TInt && s[0] == s[1] && r.tag == TyTag::TBool;
  case AluSig::FC2: return isFloatTy(s[0]) && s[0] == s[1] && r.tag == TyTag::TBool;
  case AluSig::F3: return isFloatTy(s[0]) && s[0] == s[1] && s[0] == s[2] && r == s[0];
  }
  return false;
}

bool castTypesOk(CastOp op, const Ty &src, const Ty &dst) {
  switch (op) {
  case CastOp::Bitcast: return canBitcastTy(src, dst);
  case CastOp::ZExt: case CastOp::SExt: return dst.tag == TyTag::TInt && src.tag == TyTag::TInt && widthBits(src.width) < widthBits(dst.width);
  case CastOp::Trunc: return dst.tag == TyTag::TInt && src.tag == TyTag::TInt && widthBits(dst.width) < widthBits(src.width);
  case CastOp::SIToFP: return (dst.tag == TyTag::TF64 || dst.tag == TyTag::TF32) && src.tag == TyTag::TInt && src.sign == Signedness::Signed;
  case CastOp::UIToFP: return (dst.tag == TyTag::TF64 || dst.tag == TyTag::TF32) && src.tag == TyTag::TInt && src.sign == Signedness::Unsigned;
  case CastOp::FPToSI: return dst.tag == TyTag::TInt && isFloatTy(src) && dst.sign == Signedness::Signed;
  case CastOp::FPToUI: return dst.tag == TyTag::TInt && isFloatTy(src) && dst.sign == Signedness::Unsigned;
  case CastOp::NumWiden: return (dst.tag == TyTag::TBig && src.tag == TyTag::TInt) || (isFloatTy(dst) && isFloatTy(src) && floatRank(src) < floatRank(dst));
  case CastOp::NumNarrow: return (dst.tag == TyTag::TInt && src.tag == TyTag::TBig) || (isFloatTy(dst) && isFloatTy(src) && floatRank(dst) < floatRank(src));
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

std::vector<std::vector<uint32_t>> computeTarjanSccs(const std::vector<std::vector<uint32_t>> &adj) {
  const size_t n = adj.size();
  std::vector<uint32_t> disc(n, 0u), low(n, 0u), st;
  std::vector<uint8_t> onSt(n, 0u);
  std::vector<std::vector<uint32_t>> sccs;
  std::vector<std::pair<uint32_t, size_t>> dfs;
  uint32_t timer = 0u;
  for (uint32_t root = 0u; root < n; ++root) {
    if (disc[root] != 0u) continue;
    disc[root] = low[root] = ++timer; st.push_back(root); onSt[root] = 1u; dfs.push_back({root, 0u});
    while (!dfs.empty()) {
      auto &[u, ei] = dfs.back();
      if (ei < adj[u].size()) {
        const uint32_t v = adj[u][ei++];
        if (disc[v] == 0u) { disc[v] = low[v] = ++timer; st.push_back(v); onSt[v] = 1u; dfs.push_back({v, 0u}); }
        else if (onSt[v]) low[u] = std::min(low[u], disc[v]);
      } else {
        const uint32_t doneU = u; dfs.pop_back();
        if (!dfs.empty()) low[dfs.back().first] = std::min(low[dfs.back().first], low[doneU]);
        if (low[doneU] == disc[doneU]) {
          std::vector<uint32_t> comp;
          for (;;) { const uint32_t w = st.back(); st.pop_back(); onSt[w] = 0u; comp.push_back(w); if (w == doneU) break; }
          sccs.push_back(std::move(comp));
        }
      }
    }
  }
  return sccs;
}

} // namespace idr
