// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Core IR contract tests: codec round-trips, verifier rejections, Props/Rewrite,
// physical DMP/niche layouts, Defunc, Perceus FBIP, and Tail marking.

#include "tests/TestHarness.h"

#include "Defunc.h"
#include "Layout.h"
#include "Memory.h"
#include "Props.h"
#include "Rewrite.h"
#include "Tail.h"
#include "Target/HwTarget.h"

#include <iostream>
#include <span>
#include <vector>

namespace idr::tst {

void testCodecAndVerifier() {
  std::cout << "[1/7] Codec round-trip & verifier negative checks...\n";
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
}

void testPropsAndRewrite() {
  std::cout << "[2/7] Props fixpoints & Rewrite (ConstFold / DBM / CSE / DCE)...\n";
  UIRModule mod;
  mod.entryName = "caller";
  {
    FnBuilder fb("pure_leaf", {{Ty::i64(), OwnershipMode::Borrow}}, Ty::i64());
    UOpId x = fb.rootParams()[0];
    UOpId c2 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 2));
    UOpId r = fb.emitAlu(AluOp::Mul, Ty::i64(), {x, c2});
    mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {r}, ArgPayload::none())));
  }
  {
    FnBuilder fb("caller", {{Ty::i64(), OwnershipMode::Borrow}}, Ty::i64());
    UOpId x = fb.rootParams()[0];
    UOpId c10 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 10));
    UOpId c32 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 32));
    UOpId folded = fb.emitAlu(AluOp::Add, Ty::i64(), {c10, c32});
    UOpId nz = fb.emitStmt(Op::Guard, Ty::i64(), {folded},
                           ArgPayload::makeGuard(GuardKind::NonZero, CrashCause::DivisionByZero));
    (void)fb.emitAlu(AluOp::Sub, Ty::i64(), {x, c10});
    UOpId msg = fb.emitConst(ConstVal::str("ok\n"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {msg}, ArgPayload::makeExtSym(0, "idris_rt_io_put_str"));
    UOpId y = fb.emitStmt(Op::Call, Ty::i64(), {nz}, ArgPayload::makeCall(0, "pure_leaf"));
    mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {y}, ArgPayload::none())));
  }

  ModuleProps props = analyzeModule(mod);
  CHECK(props.fns.size() == 2, "ModuleProps must cover all functions");
  CHECK(effectsCanEliminate(props.fns[0].fnEffects), "pure_leaf must have pure fnEffects");
  CHECK((props.fns[1].fnEffects & EFF_IO) != 0, "caller must have EFF_IO");

  RewriteStats stats = rewriteModule(mod);
  CHECK(stats.folded > 0 || stats.guardsEliminated > 0,
        "Rewrite must fold constant arithmetic or eliminate proven nonzero guard");
  CHECK(!verifyModule(mod, Phase::PreDefunc).has_value(),
        "module must verify cleanly after Rewrite");
}

void testLayoutDefuncMemoryTail() {
  std::cout << "[3/7] Layout (DMP & niches), Defunc, Memory (FBIP), Tail...\n";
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

  {
    UIRModule dMod;
    dMod.entryName = "use_lam";
    FnBuilder fb("use_lam", {{Ty::i64(), OwnershipMode::Borrow}}, Ty::i64());
    UOpId cap = fb.rootParams()[0];
    FnParam lamParams[2] = {{Ty::i64(), OwnershipMode::Owned}, {Ty::i64(), OwnershipMode::Owned}};
    std::vector<UOpId> lp;
    RegionId lamR = fb.enterSubRegion(RegionKind::Lambda, std::span<const FnParam>(lamParams, 2), &lp);
    UOpId sum = fb.emitAlu(AluOp::Add, Ty::i64(), {lp[0], lp[1]});
    fb.finishSubRegion(fb.emitTerm(Op::Return, {sum}, ArgPayload::none()));

    UOpId clos = fb.emitStmt(Op::Lambda, Ty::closure(0), {cap}, ArgPayload::makeLambda(0, lamR));
    UOpId c5 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 5));
    UOpId res = fb.emitStmt(Op::Apply, Ty::i64(), {clos, c5}, ArgPayload::none());
    dMod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {res}, ArgPayload::none())));

    DefuncStats ds = defunctionalizeModule(dMod);
    CHECK(ds.lambdasLowered >= 1 && ds.appliesDispatched >= 1, "Defunc must lower Lambda and Apply");
    CHECK(!verifyModule(dMod, Phase::PostDefunc).has_value(), "module must verify at PostDefunc");
  }

  {
    UIRModule mMod;
    mMod.entryName = "inc_hd";
    mMod.sums.push_back(SumDecl{0, {{}, {Ty::i64(), Ty::sum(0)}}, false});
    FnBuilder fb("inc_hd", {{Ty::sum(0), OwnershipMode::Owned}}, Ty::sum(0));
    UOpId xs = fb.rootParams()[0];
    UOpId tag = fb.emitTag(xs);

    std::vector<UOpId> pNil, pCons;
    RegionId rNil = fb.enterSubRegion(RegionKind::SwitchArm, {}, &pNil);
    UOpId nilV = fb.emitConst(ConstVal::atom(0, 0));
    fb.finishSubRegion(fb.emitTerm(Op::Return, {nilV}, ArgPayload::none()));

    RegionId rCons = fb.enterSubRegion(RegionKind::SwitchArm, {}, &pCons);
    UOpId hd = fb.emitField(0, 1, 0, Ty::i64(), xs);
    UOpId tl = fb.emitField(0, 1, 1, Ty::sum(0), xs);
    UOpId one = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 1));
    UOpId hd1 = fb.emitAlu(AluOp::Add, Ty::i64(), {hd, one});
    UOpId out = fb.emitStmt(Op::Con, Ty::sum(0), {hd1, tl}, ArgPayload::makeCon(0, 1));
    fb.finishSubRegion(fb.emitTerm(Op::Return, {out}, ArgPayload::none()));

    mMod.fns.push_back(fb.finish(fb.emitTerm(
        Op::Switch, {tag}, ArgPayload::makeSwitch({{BigIntVal::fromUInt64(0), rNil}}, rCons))));

    LayoutTable mLt = computeLayouts(mMod, hwTargetFor(TargetId::AppleM6));
    MemoryStats ms = runMemoryPass(mMod, mLt);
    CHECK(ms.resetsInserted >= 1 && ms.reusesPaired >= 1, "Memory pass must synthesize FBIP RESET+REUSE");
    CHECK(!verifyModule(mMod, Phase::PostMemory).has_value(), "FBIP module must verify at PostMemory");
  }

  {
    UIRModule tMod;
    tMod.entryName = "count_down";
    FnBuilder fb("count_down",
                 {{Ty::i64(), OwnershipMode::Borrow}, {Ty::i64(), OwnershipMode::Borrow}},
                 Ty::i64());
    UOpId n = fb.rootParams()[0], acc = fb.rootParams()[1];
    UOpId z = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 0));
    UOpId le = fb.emitAlu(AluOp::SLe, Ty::boolean(), {n, z});

    std::vector<UOpId> p0, p1;
    RegionId r0 = fb.enterSubRegion(RegionKind::SwitchArm, {}, &p0);
    fb.finishSubRegion(fb.emitTerm(Op::Return, {acc}, ArgPayload::none()));

    RegionId r1 = fb.enterSubRegion(RegionKind::SwitchArm, {}, &p1);
    UOpId one = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 1));
    UOpId n1 = fb.emitAlu(AluOp::Sub, Ty::i64(), {n, one});
    UOpId acc1 = fb.emitAlu(AluOp::Add, Ty::i64(), {acc, n});
    fb.finishSubRegion(fb.emitTerm(Op::TailCall, {n1, acc1}, ArgPayload::makeCall(0, "count_down")));

    tMod.fns.push_back(fb.finish(fb.emitTerm(
        Op::Switch, {le}, ArgPayload::makeSwitch({{BigIntVal::fromUInt64(1), r0}}, r1))));

    LayoutTable tLt = computeLayouts(tMod, hwTargetFor(TargetId::AppleM6));
    TailStats ts = runTailAndFramePass(tMod, tLt);
    CHECK(ts.tailCallsMarked >= 1, "Tail pass must mark self TailCall with NF_MUST_TAIL");
    bool foundMustTail = false;
    for (const UOpNode &nd : tMod.fns[0].nodes)
      if (nd.op == Op::TailCall && (nd.flags & NF_MUST_TAIL) != 0) foundMustTail = true;
    CHECK(foundMustTail, "TailCall node must carry NF_MUST_TAIL flag");
  }
}

} // namespace idr::tst
