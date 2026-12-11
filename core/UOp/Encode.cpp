// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Canonical binary UIR\x01 and UIRM\x01 encoder.

#include "UOp/Codec.h"
#include "UOp/Internal.h"

#include <utility>

namespace idr {

namespace {

struct WireWriter {
  std::vector<uint8_t> out;

  void writeByte(uint8_t b) { out.push_back(b); }
  void writeBool(bool b) { out.push_back(b ? 1u : 0u); }
  void writeLE(uint64_t v, uint32_t n) { for (uint32_t i = 0; i < n; ++i) out.push_back(static_cast<uint8_t>((v >> (i * 8u)) & 0xFFu)); }
  void writeNat(uint64_t n) {
    do { auto lo = static_cast<uint8_t>(n & 0x7Fu); n >>= 7; out.push_back(n != 0 ? static_cast<uint8_t>(lo | 0x80u) : lo); } while (n != 0);
  }
  template <class Range, class F>
  void writeVec(const Range &r, F &&fn) { writeNat(r.size()); for (const auto &el : r) fn(el); }
  void writeIds(std::span<const UOpId> ids) { writeVec(ids, [&](UOpId u) { writeNat(u); }); }
  void writeInteger(const BigIntVal &raw) {
    const size_t cnt = detail::trimmedMagLen(raw.magLE);
    writeBool(cnt > 0 && raw.negative); writeNat(cnt);
    out.insert(out.end(), raw.magLE.begin(), raw.magLE.begin() + static_cast<std::ptrdiff_t>(cnt));
  }
  void writeString(std::string_view s) {
    std::vector<uint32_t> cps;
    for (size_t i = 0, n = s.size(); i < n;) {
      const auto b0 = static_cast<uint8_t>(s[i]);
      const uint32_t len = (b0 < 0x80u) ? 1u : ((b0 & 0xE0u) == 0xC0u) ? 2u
                         : ((b0 & 0xF0u) == 0xE0u) ? 3u : ((b0 & 0xF8u) == 0xF0u) ? 4u : 0u;
      if (len <= 1u || i + len > n) { cps.push_back(b0); ++i; continue; }
      uint32_t cp = b0 & ((1u << (7u - len)) - 1u);
      for (uint32_t k = 1u; k < len; ++k) cp = (cp << 6u) | (static_cast<uint8_t>(s[i + k]) & 0x3Fu);
      cps.push_back(cp); i += len;
    }
    writeVec(cps, [&](uint32_t cp) { writeNat(cp); });
  }
  void writeTy(const Ty &root) {
    static const Ty kUnit = Ty::unit();
    for (std::vector<const Ty *> st{&root}; !st.empty();) {
      const Ty *t = st.back(); st.pop_back();
      writeByte(static_cast<uint8_t>(t->tag));
      switch (detail::kTyDesc[static_cast<size_t>(t->tag)].kind) {
      case detail::TyKind::Leaf: break;
      case detail::TyKind::Int: writeByte(static_cast<uint8_t>(t->width)); writeByte(static_cast<uint8_t>(t->sign)); break;
      case detail::TyKind::Meta: writeNat(t->meta); break;
      case detail::TyKind::MetaUnary: writeNat(t->meta); [[fallthrough]];
      case detail::TyKind::Unary: st.push_back(t->elems.empty() ? &kUnit : &t->elems[0]); break;
      case detail::TyKind::Prod:
        writeNat(t->elems.size());
        for (size_t i = t->elems.size(); i > 0; --i) st.push_back(&t->elems[i - 1]);
        break;
      }
    }
  }
  void writeConst(const ConstVal &c) {
    writeByte(static_cast<uint8_t>(c.tag));
    switch (c.tag) {
    case ConstTag::Unit: case ConstTag::EmptyBuilder: case ConstTag::NullToken: break;
    case ConstTag::Bool: writeBool(c.boolVal); break;
    case ConstTag::Bits: writeByte(static_cast<uint8_t>(c.width)); writeByte(static_cast<uint8_t>(c.sign)); writeInteger(c.intVal); break;
    case ConstTag::F64: writeLE(c.f64Bits, 8u); break;
    case ConstTag::Char: writeNat(c.charVal); break;
    case ConstTag::Big: writeInteger(c.intVal); break;
    case ConstTag::Str: writeString(c.strVal); break;
    case ConstTag::Atom: writeNat(c.sumId); writeNat(c.ctorId); break;
    }
  }
  void writeArg(const ArgPayload &a) {
    const auto tagIdx = static_cast<uint8_t>(a.tag);
    writeByte(tagIdx);
    for (const char *p = detail::kArgWire[tagIdx].fmt; *p != '\0'; ++p) {
      switch (*p) {
      case 'C': writeConst(a.constVal); break;
      case 'a': writeNat(a.a); break;
      case 'b': writeNat(a.b); break;
      case 'c': writeNat(a.c); break;
      case 's': writeByte(a.sub); break;
      case '2': writeByte(a.sub2); break;
      case 'f': writeBool(a.flag); break;
      case 'N': writeString(a.name); break;
      case 'L': writeString(a.loc.file); writeNat(a.loc.line); writeNat(a.loc.col); break;
      case 'M': writeLE(a.mask, 8u); break;
      case 'W': writeVec(a.switchArms, [&](const SwitchArm &arm) { writeInteger(arm.key); writeNat(arm.target); }); writeNat(a.b); break;
      case 'H': writeByte(a.sub); if (static_cast<HoleKind>(a.sub) == HoleKind::Field) writeNat(a.a); break;
      default: break;
      }
    }
  }
  void writeFnBody(const FnGraph &fg) {
    writeString(fg.fnName);
    writeVec(fg.params, [&](const FnParam &p) { writeTy(p.ty); writeByte(static_cast<uint8_t>(p.mode)); });
    writeTy(fg.retTy); writeNat(fg.root);
    writeVec(fg.nodes, [&](const UOpNode &nd) {
      writeNat(nd.nodeId); writeByte(static_cast<uint8_t>(nd.op)); writeLE(nd.flags, 2u);
      writeTy(nd.ty); writeNat(nd.home); writeIds(nd.src); writeArg(nd.arg);
    });
    writeVec(fg.regions, [&](const RegionNode &rn) {
      writeNat(rn.rgnId);
      if (rn.parent) { writeByte(1); writeNat(*rn.parent); } else writeByte(0);
      writeByte(static_cast<uint8_t>(rn.kind));
      writeIds(rn.params); writeIds(rn.stmts); writeNat(rn.term);
    });
  }
};

} // namespace

std::vector<uint8_t> encodeFn(const FnGraph &fg) {
  WireWriter w;
  w.out.assign(detail::kUirMagic.begin(), detail::kUirMagic.end());
  w.writeFnBody(fg);
  return std::move(w.out);
}

std::vector<uint8_t> encodeModule(const UIRModule &mod) {
  WireWriter w;
  w.out.assign(detail::kUirModMagic.begin(), detail::kUirModMagic.end());
  w.writeString(mod.entryName);
  w.writeVec(mod.sums, [&](const SumDecl &sd) {
    w.writeNat(sd.sumId);
    w.writeVec(sd.ctors, [&](const std::vector<Ty> &ct) { w.writeVec(ct, [&](const Ty &t) { w.writeTy(t); }); });
  });
  w.writeVec(mod.fns, [&](const FnGraph &fg) { w.writeFnBody(fg); });
  return std::move(w.out);
}

} // namespace idr
