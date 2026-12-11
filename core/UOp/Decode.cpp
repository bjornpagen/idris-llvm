// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Canonical binary UIR\x01 and UIRM\x01 sticky-error decoder.

#include "UOp/Codec.h"
#include "UOp/Internal.h"

#include <algorithm>
#include <cstddef>
#include <limits>
#include <utility>

namespace idr {

namespace {

template <size_t N>
bool hasMagic(std::span<const uint8_t> bytes, const std::array<uint8_t, N> &magic) {
  return bytes.size() >= N && std::equal(magic.begin(), magic.end(), bytes.begin());
}

struct WireReader {
  std::span<const uint8_t> data;
  size_t pos = 0;
  std::string err;

  bool ok() const { return err.empty(); }
  size_t remaining() const { return data.size() - pos; }
  void fail(std::string msg) { if (err.empty()) err = std::move(msg); }

  uint8_t readByte() {
    if (!ok()) return 0;
    if (pos >= data.size()) { fail("unexpected EOF reading byte"); return 0; }
    return data[pos++];
  }
  uint8_t readTag(std::string_view label, uint8_t maxVal) {
    const uint8_t b = readByte();
    if (ok() && b > maxVal) { fail("invalid " + std::string(label) + " code " + std::to_string(b)); return 0; }
    return b;
  }
  bool readBool() { return readTag("bool", 1) == 1; }
  uint64_t readLE(uint32_t bytes, std::string_view label) {
    if (!ok() || remaining() < bytes) { if (ok()) fail("unexpected EOF reading " + std::string(label)); return 0; }
    uint64_t v = 0;
    for (uint32_t i = 0; i < bytes; ++i) v |= static_cast<uint64_t>(data[pos + i]) << (i * 8u);
    pos += bytes; return v;
  }
  uint32_t readNat32() {
    if (!ok()) return 0;
    uint64_t acc = 0;
    for (uint32_t shift = 0;; shift += 7) {
      if (pos >= data.size()) { fail("unexpected EOF reading uleb128"); return 0; }
      const uint8_t b = data[pos++];
      if (shift >= 64 || (shift == 63 && (b & 0x7Fu) > 1u)) { fail("uleb128 overflow"); return 0; }
      acc |= static_cast<uint64_t>(b & 0x7Fu) << shift;
      if ((b & 0x80u) == 0) break;
    }
    if (acc > std::numeric_limits<uint32_t>::max()) { fail("nat exceeds u32"); return 0; }
    return static_cast<uint32_t>(acc);
  }
  uint32_t readCount(std::string_view what) {
    const uint32_t n = readNat32();
    if (ok() && n > remaining()) { fail("unexpected EOF reading " + std::string(what)); return 0; }
    return n;
  }
  template <class F> auto readVec(std::string_view what, F &&elem) {
    const uint32_t n = readCount(what);
    std::vector<decltype(elem())> out; out.reserve(n);
    for (uint32_t i = 0; ok() && i < n; ++i) out.push_back(elem());
    return out;
  }
  BigIntVal readInteger() {
    const bool neg = readBool();
    const uint32_t cnt = readCount("integer magnitude");
    BigIntVal r;
    if (!ok()) return r;
    r.negative = neg;
    r.magLE.assign(data.begin() + static_cast<std::ptrdiff_t>(pos), data.begin() + static_cast<std::ptrdiff_t>(pos + cnt));
    pos += cnt; detail::normalizeBig(r); return r;
  }
  uint32_t readChar() {
    const uint32_t cp = readNat32();
    if (ok() && cp > 0x10FFFFu) { fail("invalid Unicode code point"); return 0; }
    return cp;
  }
  std::string readString() {
    const uint32_t len = readCount("string");
    std::string s; s.reserve(len);
    for (uint32_t i = 0; ok() && i < len; ++i) {
      const uint32_t cp = readChar();
      if (!ok()) break;
      if (cp <= 0x7Fu) { s.push_back(static_cast<char>(cp)); continue; }
      const uint32_t n = cp <= 0x7FFu ? 2u : (cp <= 0xFFFFu ? 3u : 4u), lead = (n - 1u) * 6u;
      s.push_back(static_cast<char>((0xFFu << (8u - n)) | (cp >> lead)));
      for (uint32_t sh = lead; sh > 0u; sh -= 6u) s.push_back(static_cast<char>(0x80u | ((cp >> (sh - 6u)) & 0x3Fu)));
    }
    return s;
  }
  Ty readTy() {
    struct Frame { Ty node; uint32_t rem = 0; };
    for (std::vector<Frame> stack; ok();) {
      const uint8_t tagB = readTag("Ty", 23);
      if (!ok()) break;
      const auto &d = detail::kTyDesc[tagB];
      Frame fr{{static_cast<TyTag>(tagB), d.width, d.sign, 0u, {}}, 0u};
      switch (d.kind) {
      case detail::TyKind::Leaf: break;
      case detail::TyKind::Int: fr.node.width = static_cast<Width>(readTag("width", 3)); fr.node.sign = static_cast<Signedness>(readTag("signed", 1)); break;
      case detail::TyKind::Meta: fr.node.meta = readNat32(); break;
      case detail::TyKind::MetaUnary: fr.node.meta = readNat32(); [[fallthrough]];
      case detail::TyKind::Unary: fr.rem = 1u; break;
      case detail::TyKind::Prod: fr.rem = readCount("prod elems"); fr.node.elems.reserve(fr.rem); break;
      }
      if (!ok()) break;
      if (fr.rem > 0) { stack.push_back(std::move(fr)); continue; }
      Ty done = std::move(fr.node);
      while (!stack.empty()) {
        stack.back().node.elems.push_back(std::move(done));
        if (--stack.back().rem > 0) break;
        done = std::move(stack.back().node); stack.pop_back();
      }
      if (stack.empty()) return done;
    }
    return Ty::unit();
  }
  ConstVal readConst() {
    switch (readTag("ConstVal", 9)) {
    case 0: return ConstVal::unit();
    case 1: return ConstVal::boolean(readBool());
    case 2: { ConstVal c; c.tag = ConstTag::Bits; c.width = static_cast<Width>(readTag("width", 3)); c.sign = static_cast<Signedness>(readTag("signed", 1)); c.intVal = readInteger(); return c; }
    case 3: return ConstVal::f64FromBits(readLE(8u, "u64"));
    case 4: return ConstVal::ch(readChar());
    case 5: return ConstVal::big(readInteger());
    case 6: return ConstVal::str(readString());
    case 7: { const uint32_t s = readNat32(); return ConstVal::atom(s, readNat32()); }
    case 8: return ConstVal::emptyBuilder();
    case 9: return ConstVal::nullToken();
    default: return ConstVal::unit();
    }
  }
  ArgPayload readArg() {
    const uint8_t tag = readTag("ArgPayload", static_cast<uint8_t>(detail::kArgWire.size() - 1));
    if (!ok()) return ArgPayload::none();
    const auto &sp = detail::kArgWire[tag];
    ArgPayload p; p.tag = static_cast<ArgTag>(tag);
    for (const char *f = sp.fmt; *f != '\0'; ++f) {
      switch (*f) {
      case 'C': p.constVal = readConst(); break; case 'a': p.a = readNat32(); break;
      case 'b': p.b = readNat32(); break; case 'c': p.c = readNat32(); break;
      case 's': p.sub = readTag(sp.subLabel, sp.subMax); break; case '2': p.sub2 = readTag("crash", 12); break;
      case 'f': p.flag = readBool(); break; case 'N': p.name = readString(); break;
      case 'L': p.loc.file = readString(); p.loc.line = readNat32(); p.loc.col = readNat32(); break;
      case 'M': p.mask = readLE(8u, "u64"); break;
      case 'W': p.switchArms = readVec("switch arms", [&] { BigIntVal k = readInteger(); return SwitchArm{std::move(k), readNat32()}; }); p.b = readNat32(); break;
      case 'H': p.sub = readTag(sp.subLabel, sp.subMax); p.a = (static_cast<HoleKind>(p.sub) == HoleKind::Field) ? readNat32() : 0u; break;
      default: break;
      }
    }
    return p;
  }
  std::vector<UOpId> readIdList() { return readVec("id list", [&] { return readNat32(); }); }
  FnGraph readFnBody() {
    FnGraph fg; fg.fnName = readString();
    fg.params = readVec("fn params", [&] { Ty t = readTy(); return FnParam{std::move(t), static_cast<OwnershipMode>(readTag("ownership", 2))}; });
    fg.retTy = readTy(); fg.root = readNat32();
    fg.nodes = readVec("nodes", [&] {
      UOpNode nd; nd.nodeId = readNat32(); nd.op = static_cast<Op>(readTag("op", static_cast<uint8_t>(kNumOps - 1)));
      nd.flags = static_cast<uint16_t>(readLE(2u, "u16")); nd.ty = readTy(); nd.home = readNat32();
      nd.src = readIdList(); nd.arg = readArg(); return nd;
    });
    fg.regions = readVec("regions", [&] {
      RegionNode rn; rn.rgnId = readNat32();
      if (const uint8_t hasP = readTag("maybe", 1); ok() && hasP == 1) rn.parent = readNat32();
      rn.kind = static_cast<RegionKind>(readTag("rgn_kind", 11));
      rn.params = readIdList(); rn.stmts = readIdList(); rn.term = readNat32(); return rn;
    });
    return fg;
  }
};

template <class T>
Result<T> finishDecode(WireReader &r, T val, const char *what) {
  if (!r.ok()) return std::unexpected(std::move(r.err));
  if (r.remaining() != 0) return std::unexpected(std::string("trailing bytes after ") + what);
  return val;
}

} // namespace

Result<FnGraph> decodeFn(std::span<const uint8_t> bytes) {
  if (!hasMagic(bytes, detail::kUirMagic)) return std::unexpected("bad UIR magic header");
  WireReader r{bytes, detail::kUirMagic.size(), {}};
  return finishDecode(r, r.readFnBody(), "FnGraph");
}

Result<UIRModule> decodeModule(std::span<const uint8_t> bytes) {
  if (!hasMagic(bytes, detail::kUirModMagic)) return std::unexpected("bad UIRM magic header");
  WireReader r{bytes, detail::kUirModMagic.size(), {}};
  UIRModule mod;
  mod.entryName = r.readString();
  mod.sums = r.readVec("sums", [&] {
    SumDecl sd; sd.sumId = r.readNat32();
    sd.ctors = r.readVec("sum ctors", [&] { return r.readVec("ctor fields", [&] { return r.readTy(); }); });
    return sd;
  });
  mod.fns = r.readVec("fns", [&] { return r.readFnBody(); });
  return finishDecode(r, std::move(mod), "UIRModule");
}

Result<UIRModule> decodeAnyUIR(std::span<const uint8_t> bytes) {
  if (hasMagic(bytes, detail::kUirModMagic)) return decodeModule(bytes);
  if (hasMagic(bytes, detail::kUirMagic)) {
    auto fg = decodeFn(bytes);
    if (!fg) return std::unexpected(fg.error());
    UIRModule mod; mod.entryName = fg->fnName; mod.fns.push_back(std::move(*fg));
    return mod;
  }
  return std::unexpected("bad UIR/UIRM magic header");
}

} // namespace idr
