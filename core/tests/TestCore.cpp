// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Core backend contract tests: wire codec round-trips, phase/Perceus verifier
// rejections, physical DMP/niche layouts, and read-only GPU kernel extraction.

#include "tests/TestHarness.h"

#include "Arrays.h"
#include "Layout.h"
#include "Target/HwTarget.h"

#include <iostream>
#include <span>
#include <vector>

namespace idr::tst {

void testCodecAndVerifier() {
  std::cout << "[1/6] Codec round-trip & verifier negative checks...\n";
  UIRModule mod;
  mod.entryName = "add_one";
  mod.sums.push_back(SumDecl{0, {{}, {Ty::i64()}}, false});
  {
    FnBuilder fb("add_one", {{Ty::i64(), OwnershipMode::Borrow}}, Ty::i64());
    UOpId x = fb.rootParams()[0];
    UOpId c1 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 1));
    UOpId s = fb.emitAlu(AluOp::Add, Ty::i64(), {x, c1});
    mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {s}, ArgPayload::none())));
  }

  CHECK(!verifyModule(mod, Phase::PreDefunc).has_value(), "valid module must verify");

  std::vector<uint8_t> fnBytes = encodeFn(mod.fns[0]);
  CHECK(fnBytes.size() >= 4 && fnBytes[0] == 'U' && fnBytes[1] == 'I' && fnBytes[2] == 'R' &&
            fnBytes[3] == 1,
        "encodeFn magic must be UIR\\x01");
  auto decFn = decodeFn(fnBytes);
  CHECK(decFn.has_value(), "decodeFn must succeed");
  if (decFn) CHECK(*decFn == mod.fns[0], "decodeFn(encodeFn(f)) must equal f");

  std::vector<uint8_t> modBytes = encodeModule(mod);
  CHECK(modBytes.size() >= 5 && modBytes[0] == 'U' && modBytes[1] == 'I' && modBytes[2] == 'R' &&
            modBytes[3] == 'M' && modBytes[4] == 1,
        "encodeModule magic must be UIRM\\x01");
  auto decMod = decodeAnyUIR(modBytes);
  CHECK(decMod.has_value(), "decodeAnyUIR(UIRM) must succeed");
  if (decMod) {
    CHECK(decMod->entryName == mod.entryName, "entryName preserved across UIRM round-trip");
    CHECK(decMod->sums == mod.sums, "sums preserved across UIRM round-trip");
    CHECK(decMod->fns == mod.fns, "fns preserved across UIRM round-trip");
    CHECK(!verifyModule(*decMod, Phase::PreDefunc).has_value(), "decoded module must verify");
  }

  {
    FnBuilder fb("bad_unreach", {}, Ty::unit());
    FnGraph fg = fb.finish(fb.emitTerm(Op::Unreachable, {}, ArgPayload::makeUnreachable(false)));
    CHECK(verifyFn(fg, Phase::PreDefunc).has_value(), "verifier must reject untrusted Unreachable");
  }
  {
    FnBuilder fb("bad_phase", {{Ty::sum(0), OwnershipMode::Owned}}, Ty::unit());
    UOpId p = fb.rootParams()[0];
    fb.emitStmt(Op::Reset, Ty::reuseTok(), {p}, ArgPayload::none());
    UOpId u = fb.emitConst(ConstVal::unit());
    FnGraph fg = fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none()));
    CHECK(verifyFn(fg, Phase::PreDefunc, &mod).has_value(),
          "verifier must reject Op::Reset in Phase::PreDefunc");
  }
  {
    FnBuilder fb("bad_leak", {{Ty::sum(0), OwnershipMode::Owned}}, Ty::unit());
    UOpId u = fb.emitConst(ConstVal::unit());
    FnGraph fg = fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none()));
    CHECK(verifyPerceus(fg, &mod).has_value(),
          "Perceus verifier must reject leaked Owned sum parameter");
  }
}

void testLayoutAndGpuExtraction() {
  std::cout << "[2/6] Physical ADT layouts (DMP & niches) & GPU kernel extraction...\n";
  UIRModule layoutMod;
  layoutMod.sums.push_back(SumDecl{0, {{}, {Ty::i64()}}, false});
  layoutMod.sums.push_back(
      SumDecl{1, {{Ty::i8(), Ty::str(), Ty::i64(), Ty::sum(0), Ty::i16()}}, false});

  LayoutTable lt = computeLayouts(layoutMod, hwTargetFor(TargetId::AppleM6));
  const SumLayoutInfo *maybeL = lt.findSum(0);
  CHECK(maybeL != nullptr && maybeL->kind == SumLayoutKind::Niched, "Maybe must be Niched");
  if (maybeL) {
    const CtorLayout *nothingL = maybeL->findCtor(0);
    CHECK(nothingL != nullptr && nothingL->isAtom && nothingL->totalBytes == 0,
          "Niched Nothing atom must be 0 bytes");
  }
  const SumLayoutInfo *mixedL = lt.findSum(1);
  CHECK(mixedL != nullptr && mixedL->ctors.size() == 1, "Mixed layout must exist");
  if (mixedL && !mixedL->ctors.empty()) {
    const CtorLayout &cl = mixedL->ctors[0];
    CHECK(cl.ptrFieldCount == 2, "Mixed must identify 2 DMP pointer fields (TStr + TSum)");
    bool seenScalar = false;
    for (const FieldSlot &fs : cl.fields) {
      if (!fs.isDmpPtr) seenScalar = true;
      else CHECK(!seenScalar, "DMP pointer-first invariant: no pointer may appear after a scalar");
    }
    for (uint32_t logical = 0; logical < 5; ++logical) {
      CHECK(cl.findLogicalField(logical) != nullptr, "every logical field must remain addressable");
    }
  }

  const auto saxpyK = extractGpuKernels(buildSaxpyModule(), hwTargetFor(TargetId::MetalM6));
  CHECK(saxpyK.size() == 1 && !saxpyK[0].usesTensorMma, "SAXPY extracts 1 non-MMA GPU kernel");
  const auto gemmK = extractGpuKernels(buildGemmModule(), hwTargetFor(TargetId::PtxSm86));
  CHECK(gemmK.size() == 1 && gemmK[0].usesTensorMma && gemmK[0].usesAsyncCopy,
        "GEMM on Ampere extracts 1 Tensor MMA + cp.async kernel");
}

} // namespace idr::tst
