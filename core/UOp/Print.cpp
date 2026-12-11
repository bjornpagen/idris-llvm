// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Canonical ASCII `.uir` printer for FnGraph and UIRModule.

#include "UOp/Codec.h"
#include "UOp/Meta.h"

#include <sstream>
#include <unordered_map>

namespace idr {

namespace {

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
  switch (a.tag) {
  case ArgTag::None: break;
  case ArgTag::Const: os << " "; printConst(os, a.constVal); break;
  case ArgTag::ParamSlot: os << " slot=" << a.a << " " << ownershipName(static_cast<OwnershipMode>(a.sub)); break;
  case ArgTag::Alu: os << "." << aluOpName(static_cast<AluOp>(a.sub)); break;
  case ArgTag::Cast: os << "." << castOpName(static_cast<CastOp>(a.sub)); break;
  case ArgTag::Guard: os << "." << guardKindName(static_cast<GuardKind>(a.sub)) << " cause=" << crashCauseName(static_cast<CrashCause>(a.sub2)); break;
  case ArgTag::Crash: os << "." << crashCauseName(static_cast<CrashCause>(a.sub2)); break;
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
  case ArgTag::MemoForce: os << "." << memoModeName(static_cast<MemoMode>(a.sub)); if (!a.loc.file.empty()) os << " @" << a.loc.file << ":" << a.loc.line << ":" << a.loc.col; break;
  case ArgTag::ArrayBuild: os << " rank=" << a.a << " r" << a.b; break;
  case ArgTag::ArrayView: os << " rank=" << a.a; break;
  case ArgTag::Range: os << "." << axisKindName(static_cast<AxisKind>(a.sub)) << " r" << a.b; break;
  case ArgTag::Reduce: os << "." << acOpName(static_cast<AcOp>(a.sub)) << " r" << a.b; break;
  case ArgTag::Alloc: os << "." << allocKindName(static_cast<AllocKind>(a.sub)); break;
  case ArgTag::Load: os << "." << loadModeName(static_cast<LoadMode>(a.sub)); break;
  case ArgTag::Store: os << "." << storeModeName(static_cast<StoreMode>(a.sub)); break;
  case ArgTag::Drop: os << "." << dropKindName(static_cast<DropKind>(a.sub)); break;
  case ArgTag::Hole:
    static constexpr std::string_view kHoles[4] = {".root", ".field#", ".fill", ".take"};
    os << kHoles[a.sub & 3u]; if (static_cast<HoleKind>(a.sub) == HoleKind::Field) os << a.a; break;
  case ArgTag::Frame: os << "." << frameKindName(static_cast<FrameKind>(a.sub)) << " " << a.a; break;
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
  joinWith(os, fg.params, ", ", [&](const FnParam &p) { os << ownershipName(p.mode) << " " << showTy(p.ty); });
  os << ") -> " << showTy(fg.retTy) << " {\n";
  std::unordered_map<UOpId, bool> inStmts;
  for (const auto &rn : fg.regions) for (UOpId s : rn.stmts) inStmts[s] = true;
  std::unordered_map<RegionId, std::vector<const UOpNode *>> pureByRgn;
  for (const auto &nd : fg.nodes) if (opRole(nd.op) == OpRole::RolePure && !inStmts.contains(nd.nodeId)) pureByRgn[nd.home].push_back(&nd);
  for (const auto &rn : fg.regions) {
    os << "  region r" << rn.rgnId << " " << regionKindName(rn.kind);
    if (rn.parent) os << " parent=r" << *rn.parent;
    os << "(";
    joinWith(os, rn.params, ", ", [&](UOpId p) {
      os << "v" << p;
      if (const auto *pn = fg.findNode(p)) {
        os << ":" << showTy(pn->ty);
        if (pn->arg.tag == ArgTag::ParamSlot) os << " " << ownershipName(static_cast<OwnershipMode>(pn->arg.sub));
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
