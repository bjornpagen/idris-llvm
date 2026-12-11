// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Built-in GPU kernel UOp IR demos (SAXPY, Reduce, GEMM) for Metal/PTX testing.

#include "Driver/Cli.h"

#include <span>
#include <utility>
#include <vector>

namespace idr::drv {

namespace {

std::pair<RegionId, UOpId> enterIv(FnBuilder &fb, RegionKind rk) {
  FnParam iv{Ty::i64(), OwnershipMode::Borrow};
  std::vector<UOpId> ps;
  return {fb.enterSubRegion(rk, std::span<const FnParam>(&iv, 1), &ps), ps[0]};
}
UOpId ldF32(FnBuilder &fb, UOpId a, UOpId i) {
  return fb.emitStmt(Op::Load, Ty::f32(), {a, i}, ArgPayload::makeLoad(LoadMode::Borrow));
}
void stF32(FnBuilder &fb, UOpId a, UOpId i, UOpId v) {
  fb.emitStmt(Op::Store, Ty::unit(), {a, i, v}, ArgPayload::makeStore(StoreMode::Raw));
}
UOpId idx2d(FnBuilder &fb, UOpId r, UOpId stride, UOpId c) {
  return fb.emitAlu(AluOp::Add, Ty::i64(), {fb.emitAlu(AluOp::Mul, Ty::i64(), {r, stride}), c});
}
UOpId retUnit(FnBuilder &fb) { return fb.emitTerm(Op::Return, {fb.emitConst(ConstVal::unit())}, ArgPayload::none()); }
UIRModule finishDemo(std::string entry, FnBuilder &fb) {
  UIRModule m; m.entryName = std::move(entry); m.fns.push_back(fb.finish(retUnit(fb))); return m;
}

} // namespace

UIRModule buildDemo(DemoKind dk) {
  const FnParam arrB{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
      arrU{Ty::larray(1, Ty::f32()), OwnershipMode::Unique}, i64B{Ty::i64(), OwnershipMode::Borrow};
  switch (dk) {
  case DemoKind::GpuSaxpy: {
    FnBuilder fb("saxpy_f32", {arrB, arrU, {Ty::f32(), OwnershipMode::Borrow}, i64B}, Ty::unit());
    const auto &p = fb.rootParams();
    auto [bodyR, iv] = enterIv(fb, RegionKind::RangeBody);
    stF32(fb, p[1], iv, fb.emitAlu(AluOp::Fma, Ty::f32(), {p[2], ldF32(fb, p[0], iv), ldF32(fb, p[1], iv)}));
    fb.finishSubRegion(retUnit(fb));
    fb.emitStmt(Op::Range, Ty::unit(), {p[3]}, ArgPayload::makeRange(AxisKind::Loop, bodyR));
    return finishDemo("saxpy_f32", fb);
  }
  case DemoKind::GpuReduce: {
    FnBuilder fb("reduce_sum_f32", {arrB, arrU, i64B}, Ty::unit());
    const auto &p = fb.rootParams();
    auto [bodyR, iv] = enterIv(fb, RegionKind::ReduceBody);
    fb.finishSubRegion(fb.emitTerm(Op::Return, {ldF32(fb, p[0], iv)}, ArgPayload::none()));
    UOpId sum = fb.emitStmt(Op::Reduce, Ty::f32(), {p[2], fb.emitConst(ConstVal::f64(0.0), Ty::f32())},
                            ArgPayload::makeReduce(AcOp::Add, bodyR));
    stF32(fb, p[1], fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 0)), sum);
    return finishDemo("reduce_sum_f32", fb);
  }
  case DemoKind::GpuGemm: {
    FnBuilder fb("gemm_f32", {arrB, arrB, arrU, i64B, i64B, i64B}, Ty::unit());
    const auto &p = fb.rootParams();
    auto [rowR, row] = enterIv(fb, RegionKind::RangeBody);
    auto [colR, col] = enterIv(fb, RegionKind::RangeBody);
    auto [kR, k] = enterIv(fb, RegionKind::ReduceBody);
    UOpId prod = fb.emitAlu(AluOp::FMul, Ty::f32(),
                            {ldF32(fb, p[0], idx2d(fb, row, p[5], k)), ldF32(fb, p[1], idx2d(fb, k, p[4], col))});
    fb.finishSubRegion(fb.emitTerm(Op::Return, {prod}, ArgPayload::none()));
    UOpId dot = fb.emitStmt(Op::Reduce, Ty::f32(), {p[5], fb.emitConst(ConstVal::f64(0.0), Ty::f32())},
                            ArgPayload::makeReduce(AcOp::Add, kR));
    stF32(fb, p[2], idx2d(fb, row, p[4], col), dot);
    fb.finishSubRegion(retUnit(fb));
    fb.emitStmt(Op::Range, Ty::unit(), {p[4]}, ArgPayload::makeRange(AxisKind::Loop, colR));
    fb.finishSubRegion(retUnit(fb));
    fb.emitStmt(Op::Range, Ty::unit(), {p[3]}, ArgPayload::makeRange(AxisKind::Loop, rowR));
    return finishDemo("gemm_f32", fb);
  }
  case DemoKind::None: return {};
  }
  return {};
}

} // namespace idr::drv
