// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// End-to-end native executable contract tests linked against libidris_rt_checked.a
// and uop_core_test main runner.

#include "tests/TestHarness.h"

#include <iostream>
#include <vector>

namespace idr::tst {

namespace {

UIRModule makeHelloMod() {
  UIRModule mod;
  mod.entryName = "main_io";
  FnBuilder fb("main_io", {}, Ty::unit());
  UOpId s = fb.emitConst(ConstVal::str("hello from idris-llvm\n"));
  fb.emitStmt(Op::ExtCall, Ty::unit(), {s}, ArgPayload::makeExtSym(0, "idris_rt_io_put_str"));
  UOpId u = fb.emitConst(ConstVal::unit());
  mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none())));
  return mod;
}

UIRModule makeExit42Mod() {
  UIRModule mod;
  mod.entryName = "main_io";
  FnBuilder fb("main_io", {}, Ty::unit());
  UOpId c = fb.emitConst(ConstVal::bitsU(Width::W8, 42));
  fb.emitStmt(Op::ExtCall, Ty::unit(), {c}, ArgPayload::makeExtSym(3, "idris_rt_exit"));
  UOpId u = fb.emitConst(ConstVal::unit());
  mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none())));
  return mod;
}

UIRModule makeEuclidAndFbipMod() {
  UIRModule mod;
  mod.entryName = "main_io";
  mod.sums.push_back(SumDecl{0, {{}, {Ty::i64(), Ty::sum(0)}}, false});

  {
    FnBuilder fb("inc_head", {{Ty::sum(0), OwnershipMode::Owned}}, Ty::sum(0));
    UOpId xs = fb.rootParams()[0];
    UOpId tag = fb.emitTag(xs);

    std::vector<UOpId> p0, p1;
    RegionId r0 = fb.enterSubRegion(RegionKind::SwitchArm, {}, &p0);
    fb.emitStmt(Op::Drop, Ty::unit(), {xs}, ArgPayload::makeDrop(DropKind::Full));
    UOpId nilV = fb.emitConst(ConstVal::atom(0, 0));
    fb.finishSubRegion(fb.emitTerm(Op::Return, {nilV}, ArgPayload::none()));

    RegionId r1 = fb.enterSubRegion(RegionKind::SwitchArm, {}, &p1);
    UOpId hd = fb.emitField(0, 1, 0, Ty::i64(), xs);
    UOpId tl = fb.emitField(0, 1, 1, Ty::sum(0), xs);
    fb.emitStmt(Op::Dup, Ty::unit(), {tl}, ArgPayload::none());
    UOpId tok = fb.emitStmt(Op::Reset, Ty::reuseTok(), {xs}, ArgPayload::none());
    UOpId one = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 1));
    UOpId hd1 = fb.emitAlu(AluOp::Add, Ty::i64(), {hd, one});
    UOpId out = fb.emitStmt(Op::Reuse, Ty::sum(0), {tok, hd1, tl}, ArgPayload::makeReuse(0, 1));
    fb.finishSubRegion(fb.emitTerm(Op::Return, {out}, ArgPayload::none()));

    mod.fns.push_back(fb.finish(fb.emitTerm(
        Op::Switch, {tag}, ArgPayload::makeSwitch({{BigIntVal::fromUInt64(0), r0}}, r1))));
  }

  {
    FnBuilder fb("sum_down",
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
    fb.finishSubRegion(fb.emitTerm(Op::TailCall, {n1, acc1}, ArgPayload::makeCall(1, "sum_down"), NF_MUST_TAIL));

    mod.fns.push_back(fb.finish(fb.emitTerm(
        Op::Switch, {le}, ArgPayload::makeSwitch({{BigIntVal::fromUInt64(1), r0}}, r1))));
  }

  {
    FnBuilder fb("main_io", {}, Ty::unit());
    UOpId neg7 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, -7));
    UOpId three = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 3));
    UOpId nz = fb.emitStmt(Op::Guard, Ty::i64(), {three},
                           ArgPayload::makeGuard(GuardKind::NonZero, CrashCause::DivisionByZero));
    UOpId q = fb.emitAlu(AluOp::EuclidDiv, Ty::i64(), {neg7, nz});
    UOpId r = fb.emitAlu(AluOp::EuclidMod, Ty::i64(), {neg7, nz});

    UOpId nilV = fb.emitConst(ConstVal::atom(0, 0));
    UOpId v99 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 99));
    UOpId node2 = fb.emitStmt(Op::Con, Ty::sum(0), {v99, nilV}, ArgPayload::makeCon(0, 1));
    UOpId v41 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 41));
    UOpId node1 = fb.emitStmt(Op::Con, Ty::sum(0), {v41, node2}, ArgPayload::makeCon(0, 1));
    UOpId upd = fb.emitStmt(Op::Call, Ty::sum(0), {node1}, ArgPayload::makeCall(0, "inc_head"));
    UOpId hd = fb.emitField(0, 1, 0, Ty::i64(), upd);
    fb.emitStmt(Op::Drop, Ty::unit(), {upd}, ArgPayload::makeDrop(DropKind::Full));

    UOpId n50k = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 50000));
    UOpId z0 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 0));
    UOpId tailSum = fb.emitStmt(Op::Call, Ty::i64(), {n50k, z0}, ArgPayload::makeCall(1, "sum_down"));

    UOpId sp = fb.emitConst(ConstVal::str(" "));
    UOpId nl = fb.emitConst(ConstVal::str("\n"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {q}, ArgPayload::makeExtSym(2, "idris_rt_io_put_s"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {sp}, ArgPayload::makeExtSym(0, "idris_rt_io_put_str"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {r}, ArgPayload::makeExtSym(2, "idris_rt_io_put_s"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {sp}, ArgPayload::makeExtSym(0, "idris_rt_io_put_str"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {hd}, ArgPayload::makeExtSym(2, "idris_rt_io_put_s"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {sp}, ArgPayload::makeExtSym(0, "idris_rt_io_put_str"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {tailSum}, ArgPayload::makeExtSym(2, "idris_rt_io_put_s"));
    fb.emitStmt(Op::ExtCall, Ty::unit(), {nl}, ArgPayload::makeExtSym(0, "idris_rt_io_put_str"));

    UOpId u = fb.emitConst(ConstVal::unit());
    mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none())));
  }
  return mod;
}

} // namespace

void testNativeCheckedExecutables() {
  std::cout << "[6/6] Native executables linked against libidris_rt_checked.a...\n";

  {
    auto rr = compileLinkAndRunChecked(makeHelloMod(), "hello");
    CHECK(rr.has_value(), "hello build/run failed: " + (rr ? "" : rr.error()));
    if (rr) {
      CHECK(rr->termSignal == 0 && rr->exitCode == 0,
            "hello must exit 0 (got code=" + std::to_string(rr->exitCode) +
                " sig=" + std::to_string(rr->termSignal) + " err=" + rr->err + ")");
      CHECK(rr->out == "hello from idris-llvm\n", "hello stdout mismatch: got '" + rr->out + "'");
    }
  }
  {
    auto rr = compileLinkAndRunChecked(makeExit42Mod(), "exit42");
    CHECK(rr.has_value(), "exit42 build/run failed: " + (rr ? "" : rr.error()));
    if (rr) {
      CHECK(rr->termSignal == 0 && rr->exitCode == 42,
            "exit42 must exit 42 (got code=" + std::to_string(rr->exitCode) +
                " sig=" + std::to_string(rr->termSignal) + " err=" + rr->err + ")");
    }
  }
  {
    UIRModule m = makeEuclidAndFbipMod();
    auto vErr = verifyModule(m, Phase::PostFrames);
    CHECK(!vErr.has_value(), "PostFrames FBIP+musttail module must verify: " + (vErr ? *vErr : ""));
    auto rr = compileLinkAndRunChecked(m, "fbip_postframes");
    CHECK(rr.has_value(), "fbip_postframes build/run failed: " + (rr ? "" : rr.error()));
    if (rr) {
      const std::string expected = "-3 2 42 1250025000\n";
      CHECK(rr->termSignal == 0 && rr->exitCode == 0,
            "fbip_postframes must exit 0 with zero leaks (err=" + rr->err + ")");
      CHECK(rr->out == expected,
            "fbip_postframes stdout mismatch: got '" + rr->out + "' expected '" + expected + "'");
    }
  }
}

} // namespace idr::tst

int main() {
  idr::tst::testCodecAndVerifier();
  idr::tst::testLayoutAndGpuExtraction();
  idr::tst::testMetalGpuLive();
  idr::tst::testNvidiaPtxAmpere();
  idr::tst::testAmdZen3Codegen();
  idr::tst::testNativeCheckedExecutables();

  std::cout << "uop_core_test: " << idr::tst::gChecks << " checks, "
            << idr::tst::gFailures << " failures.\n";
  return idr::tst::gFailures == 0 ? 0 : 1;
}
