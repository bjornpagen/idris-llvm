// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Canonical ASCII `.uir` printer for FnGraph and UIRModule.

#include "UOp/Codec.h"
#include "UOp/Meta.h"

#include <array>
#include <span>
#include <sstream>
#include <unordered_map>

namespace idr {

namespace {

constexpr std::array<std::string_view, 52> kAluNames = {{
    "neg", "bitnot", "not", "fneg", "sqrt", "sin", "cos", "tan", "asin", "acos", "atan",
    "exp", "log", "floor", "ceil", "recip", "to_char_s", "to_char_u", "minus_leads_s", "minus_leads_f",
    "add", "sub", "mul", "udiv", "urem", "ediv", "emod", "fadd", "fsub", "fmul", "fdiv", "fpow",
    "and", "or", "xor", "shl_s", "shl_u", "shr_s", "shr_u", "eq", "ne", "slt", "sle", "ult", "ule",
    "feq", "fne", "flt", "fle", "min", "max", "fma",
}};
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

std::string_view tblName(std::span<const std::string_view> t, uint8_t i) {
  return i < t.size() ? t[i] : "invalid";
}

std::span<const std::string_view> subTableFor(ArgTag tag) {
  switch (tag) {
  case ArgTag::Alu: return kAluNames;       case ArgTag::Cast: return kCastNames;
  case ArgTag::Guard: return kGuardNames;   case ArgTag::MemoForce: return kMemoNames;
  case ArgTag::Range: return kAxisNames;    case ArgTag::Reduce: return kAcNames;
  case ArgTag::Alloc: return kAllocNames;   case ArgTag::Load: return kLoadNames;
  case ArgTag::Store: return kStoreNames;   case ArgTag::Drop: return kDropNames;
  case ArgTag::Frame: return kFrameNames;
  default: return {};
  }
}

template <class Vec, class F>
void joinWith(std::ostringstream &os, const Vec &v, const char *sep, F &&fn) {
  for (size_t i = 0; i < v.size(); ++i) { if (i > 0) os << sep; fn(v[i]); }
}

void printConst(std::ostringstream &os, const ConstVal &cv) {
  switch (cv.tag) {
  case ConstTag::Unit: os << "()"; break;
  case ConstTag::Bool: os << (cv.boolVal ? "true" : "false"); break;
  case ConstTag::Bits: os << (cv.sign == Signedness::Signed ? "i" : "u") << widthBits(cv.width) << "#" << cv.intVal.toDecimal(); break;
  case ConstTag::F64: os << "f64@0x" << std::hex << cv.f64Bits << std::dec; break;
  case ConstTag::Char: os << "char#" << cv.charVal; break;
  case ConstTag::Big: os << "big#" << cv.intVal.toDecimal(); break;
  case ConstTag::Str: os << '"' << cv.strVal << '"'; break;
  case ConstTag::Atom: os << "atom#" << cv.sumId << "." << cv.ctorId; break;
  case ConstTag::EmptyBuilder: os << "empty_builder"; break;
  case ConstTag::NullToken: os << "null_tok"; break;
  }
}

void printArg(std::ostringstream &os, const ArgPayload &a) {
  if (auto subT = subTableFor(a.tag); !subT.empty()) {
    os << "." << tblName(subT, a.sub);
    if (a.tag == ArgTag::Guard) os << " cause=" << tblName(kCrashNames, a.sub2);
    else if (a.tag == ArgTag::MemoForce && !a.loc.file.empty()) os << " @" << a.loc.file << ":" << a.loc.line << ":" << a.loc.col;
    else if (a.tag == ArgTag::Range || a.tag == ArgTag::Reduce) os << " r" << a.b;
    else if (a.tag == ArgTag::Frame) os << " " << a.a;
    return;
  }
  switch (a.tag) {
  case ArgTag::None: break;
  case ArgTag::Const: os << " "; printConst(os, a.constVal); break;
  case ArgTag::ParamSlot: os << " slot=" << a.a << " " << tblName(kOwnershipNames, a.sub); break;
  case ArgTag::Crash: os << "." << tblName(kCrashNames, a.sub2); break;
  case ArgTag::Unreachable: os << (a.flag ? " trusted" : " untrusted"); break;
  case ArgTag::Call: case ArgTag::ExtSym: os << " @" << a.name << "#" << a.a; break;
  case ArgTag::Region: case ArgTag::ArrayUpdate: os << " r" << a.b; break;
  case ArgTag::Jump: os << " -> r" << a.b; break;
  case ArgTag::Switch:
    os << " ["; joinWith(os, a.switchArms, ", ", [&](const auto &arm) { os << arm.key.toDecimal() << " => r" << arm.target; });
    os << ", _ => r" << a.b << "]"; break;
  case ArgTag::Wait: os << " resume=r" << a.b << " cancel=r" << a.c; break;
  case ArgTag::Con: case ArgTag::Reuse:
    os << " sum#" << a.a << "." << a.b;
    if (a.mask != 0) os << (a.tag == ArgTag::Con ? " holes=0x" : " keep=0x") << std::hex << a.mask << std::dec;
    break;
  case ArgTag::Field: os << " sum#" << a.a << "." << a.b << "[" << a.c << "]"; break;
  case ArgTag::Lambda: os << " clos#" << a.a << " r" << a.b; break;
  case ArgTag::MemoDelay: os << (a.flag ? " caf" : "") << " r" << a.b; break;
  case ArgTag::ArrayBuild: os << " rank=" << a.a << " r" << a.b; break;
  case ArgTag::ArrayView: os << " rank=" << a.a; break;
  case ArgTag::Hole:
    static constexpr std::string_view kHoles[4] = {".root", ".field#", ".fill", ".take"};
    os << kHoles[a.sub & 3u]; if (static_cast<HoleKind>(a.sub) == HoleKind::Field) os << a.a; break;
  default: break;
  }
}

void printNodeLine(std::ostringstream &os, const UOpNode &nd) {
  os << "    v" << nd.nodeId << " : " << showTy(nd.ty) << " = " << opName(nd.op);
  printArg(os, nd.arg);
  if (nd.flags != 0) os << " [flags=0x" << std::hex << nd.flags << std::dec << "]";
  if (!nd.src.empty()) { os << " ("; joinWith(os, nd.src, ", ", [&](UOpId s) { os << "v" << s; }); os << ")"; }
  os << "\n";
}

} // namespace

std::string printFn(const FnGraph &fg) {
  std::ostringstream os;
  os << "fn @" << fg.fnName << "(";
  joinWith(os, fg.params, ", ", [&](const FnParam &p) { os << tblName(kOwnershipNames, static_cast<uint8_t>(p.mode)) << " " << showTy(p.ty); });
  os << ") -> " << showTy(fg.retTy) << " {\n";
  std::unordered_map<UOpId, bool> inStmts;
  for (const auto &rn : fg.regions) for (UOpId s : rn.stmts) inStmts[s] = true;
  std::unordered_map<RegionId, std::vector<const UOpNode *>> pureByRgn;
  for (const auto &nd : fg.nodes) if (opRole(nd.op) == OpRole::RolePure && !inStmts.contains(nd.nodeId)) pureByRgn[nd.home].push_back(&nd);
  for (const auto &rn : fg.regions) {
    os << "  region r" << rn.rgnId << " " << tblName(kRegionNames, static_cast<uint8_t>(rn.kind));
    if (rn.parent) os << " parent=r" << *rn.parent;
    os << "(";
    joinWith(os, rn.params, ", ", [&](UOpId p) {
      os << "v" << p;
      if (const auto *pn = fg.findNode(p)) {
        os << ":" << showTy(pn->ty);
        if (pn->arg.tag == ArgTag::ParamSlot) os << " " << tblName(kOwnershipNames, pn->arg.sub);
      }
    });
    os << ") {\n";
    if (auto it = pureByRgn.find(rn.rgnId); it != pureByRgn.end()) for (const UOpNode *p : it->second) printNodeLine(os, *p);
    for (UOpId s : rn.stmts) { if (const auto *snd = fg.findNode(s)) printNodeLine(os, *snd); else os << "    <missing stmt v" << s << ">\n"; }
    if (const auto *tnd = fg.findNode(rn.term)) printNodeLine(os, *tnd); else os << "    <missing term v" << rn.term << ">\n";
    os << "  }\n";
  }
  return os.str() + "}\n";
}

std::string printModule(const UIRModule &mod) {
  std::ostringstream os; os << "module \"" << mod.entryName << "\"\n";
  for (const auto &sd : mod.sums) {
    os << "sum#" << sd.sumId << " {\n";
    for (size_t c = 0; c < sd.ctors.size(); ++c) {
      os << "  ctor#" << c << "("; joinWith(os, sd.ctors[c], ", ", [&](const Ty &t) { os << showTy(t); }); os << ")\n";
    }
    os << "}\n";
  }
  for (const auto &fg : mod.fns) os << printFn(fg);
  return os.str();
}

} // namespace idr
