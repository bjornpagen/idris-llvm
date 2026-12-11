// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Test assertion tracker, checked native build/exec harness, and shared GPU
// benchmark UOp module builders.

#include "tests/TestHarness.h"

#include "Arrays.h"
#include "Defunc.h"
#include "EmitLLVM.h"
#include "Layout.h"
#include "Memory.h"
#include "Rewrite.h"
#include "Tail.h"
#include "Target/HwTarget.h"

#include <filesystem>
#include <fstream>
#include <iostream>
#include <span>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

#ifndef IDRIS_LLVM_DEFAULT_CLANG
#define IDRIS_LLVM_DEFAULT_CLANG ""
#endif
#ifndef IDRIS_LLVM_DEFAULT_RT_CHECKED
#define IDRIS_LLVM_DEFAULT_RT_CHECKED ""
#endif
#ifndef IDRIS_LLVM_DEFAULT_GMP
#define IDRIS_LLVM_DEFAULT_GMP ""
#endif

namespace idr::tst {

int gFailures = 0;
int gChecks = 0;

void checkImpl(bool cond, const char *expr, const std::string &msg, int line) {
  ++gChecks;
  if (!cond) {
    ++gFailures;
    std::cerr << "FAIL [line " << line << "] (" << expr << "): " << msg << "\n";
  }
}

namespace {

RunResult runExe(const std::string &path) {
  RunResult res;
  int outPipe[2] = {-1, -1}, errPipe[2] = {-1, -1};
  if (pipe(outPipe) != 0 || pipe(errPipe) != 0) return res;

  pid_t pid = fork();
  if (pid == 0) {
    dup2(outPipe[1], STDOUT_FILENO);
    dup2(errPipe[1], STDERR_FILENO);
    close(outPipe[0]); close(outPipe[1]); close(errPipe[0]); close(errPipe[1]);
    char *argv[] = {const_cast<char *>(path.c_str()), nullptr};
    execv(path.c_str(), argv);
    _exit(127);
  }
  close(outPipe[1]);
  close(errPipe[1]);

  auto readAll = [](int fd) -> std::string {
    std::string s;
    char buf[4096];
    for (;;) {
      ssize_t n = read(fd, buf, sizeof(buf));
      if (n <= 0) break;
      s.append(buf, static_cast<size_t>(n));
    }
    close(fd);
    return s;
  };
  res.out = readAll(outPipe[0]);
  res.err = readAll(errPipe[0]);

  int status = 0;
  if (waitpid(pid, &status, 0) > 0) {
    if (WIFEXITED(status)) res.exitCode = WEXITSTATUS(status);
    else if (WIFSIGNALED(status)) res.termSignal = WTERMSIG(status);
  }
  return res;
}

} // namespace

Result<RunResult> compileLinkAndRunChecked(UIRModule mod, const std::string &tag, bool skipRewrite) {
  const HwTarget host = hostHwTarget();
  defunctionalizeModule(mod);
  if (!skipRewrite) rewriteModule(mod);
  runArraysAndRangeify(mod, host);
  LayoutTable layouts = computeLayouts(mod, host);
  runMemoryPass(mod, layouts);
  runTailAndFramePass(mod, layouts);

  LlvmEmitOptions opts;
  opts.target = host;
  opts.checkedRuntime = true;
  opts.optimize = true;
  opts.emitObject = true;
  opts.programName = tag;
  opts.clangPath = IDRIS_LLVM_DEFAULT_CLANG;
  opts.runtimeArchivePath = IDRIS_LLVM_DEFAULT_RT_CHECKED;
  opts.gmpArchivePath = IDRIS_LLVM_DEFAULT_GMP;

  auto emitted = emitLLVM(mod, layouts, opts);
  if (!emitted) return std::unexpected("emitLLVM failed for " + tag + ": " + emitted.error());
  if (emitted->objectBytes.empty()) return std::unexpected("emitLLVM produced empty object for " + tag);

  std::string base = "/tmp/idris_llvm_test_" + tag + "_" + std::to_string(getpid());
  std::string objPath = base + ".o", exePath = base;
  {
    std::ofstream ofs(objPath, std::ios::binary | std::ios::trunc);
    ofs.write(reinterpret_cast<const char *>(emitted->objectBytes.data()),
              static_cast<std::streamsize>(emitted->objectBytes.size()));
    if (!ofs) return std::unexpected("failed to write " + objPath);
  }
  auto linked = linkExecutable(objPath, exePath, opts, emitted->maxStackBytes, emitted->maxFrameBytes);
  std::error_code ec;
  std::filesystem::remove(objPath, ec);
  if (!linked) return std::unexpected("linkExecutable failed for " + tag + ": " + linked.error());

  RunResult rr = runExe(exePath);
  std::filesystem::remove(exePath, ec);
  return rr;
}

UIRModule buildSaxpyModule() {
  UIRModule mod;
  mod.entryName = "saxpy_f32";
  FnBuilder fb("saxpy_f32",
               {{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
                {Ty::larray(1, Ty::f32()), OwnershipMode::Unique},
                {Ty::f32(), OwnershipMode::Borrow},
                {Ty::i64(), OwnershipMode::Borrow}},
               Ty::unit());
  UOpId x = fb.rootParams()[0], y = fb.rootParams()[1], a = fb.rootParams()[2], n = fb.rootParams()[3];

  FnParam ivSpec{Ty::i64(), OwnershipMode::Borrow};
  std::vector<UOpId> bp;
  RegionId br = fb.enterSubRegion(RegionKind::RangeBody, std::span<const FnParam>(&ivSpec, 1), &bp);
  UOpId xi = fb.emitStmt(Op::Load, Ty::f32(), {x, bp[0]}, ArgPayload::makeLoad(LoadMode::Borrow));
  UOpId yi = fb.emitStmt(Op::Load, Ty::f32(), {y, bp[0]}, ArgPayload::makeLoad(LoadMode::Borrow));
  UOpId r = fb.emitAlu(AluOp::Fma, Ty::f32(), {a, xi, yi});
  fb.emitStmt(Op::Store, Ty::unit(), {y, bp[0], r}, ArgPayload::makeStore(StoreMode::Raw));
  UOpId bu = fb.emitConst(ConstVal::unit());
  fb.finishSubRegion(fb.emitTerm(Op::Return, {bu}, ArgPayload::none()));

  fb.emitStmt(Op::Range, Ty::unit(), {n}, ArgPayload::makeRange(AxisKind::Loop, br));
  UOpId u = fb.emitConst(ConstVal::unit());
  mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none())));
  return mod;
}

UIRModule buildReduceModule() {
  UIRModule mod;
  mod.entryName = "reduce_f32";
  FnBuilder fb("reduce_f32",
               {{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
                {Ty::larray(1, Ty::f32()), OwnershipMode::Unique},
                {Ty::i64(), OwnershipMode::Borrow}},
               Ty::unit());
  UOpId x = fb.rootParams()[0], out = fb.rootParams()[1], n = fb.rootParams()[2];

  FnParam ivSpec{Ty::i64(), OwnershipMode::Borrow};
  std::vector<UOpId> bp;
  RegionId br = fb.enterSubRegion(RegionKind::ReduceBody, std::span<const FnParam>(&ivSpec, 1), &bp);
  UOpId xi = fb.emitStmt(Op::Load, Ty::f32(), {x, bp[0]}, ArgPayload::makeLoad(LoadMode::Borrow));
  fb.finishSubRegion(fb.emitTerm(Op::Return, {xi}, ArgPayload::none()));

  UOpId zf = fb.emitConst(ConstVal::f64(0.0), Ty::f32());
  UOpId sum = fb.emitStmt(Op::Reduce, Ty::f32(), {n, zf}, ArgPayload::makeReduce(AcOp::Add, br));
  UOpId z0 = fb.emitConst(ConstVal::bits(Width::W64, Signedness::Signed, 0));
  fb.emitStmt(Op::Store, Ty::unit(), {out, z0, sum}, ArgPayload::makeStore(StoreMode::Raw));
  UOpId u = fb.emitConst(ConstVal::unit());
  mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none())));
  return mod;
}

UIRModule buildGemmModule() {
  UIRModule mod;
  mod.entryName = "gemm_f32";
  FnBuilder fb("gemm_f32",
               {{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
                {Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
                {Ty::larray(1, Ty::f32()), OwnershipMode::Unique},
                {Ty::i64(), OwnershipMode::Borrow},
                {Ty::i64(), OwnershipMode::Borrow},
                {Ty::i64(), OwnershipMode::Borrow}},
               Ty::unit());
  UOpId matA = fb.rootParams()[0], matB = fb.rootParams()[1], matC = fb.rootParams()[2];
  UOpId dimM = fb.rootParams()[3], dimN = fb.rootParams()[4], dimK = fb.rootParams()[5];

  FnParam ivSpec{Ty::i64(), OwnershipMode::Borrow};
  std::vector<UOpId> rowP, colP, kP;
  RegionId rowR = fb.enterSubRegion(RegionKind::RangeBody, std::span<const FnParam>(&ivSpec, 1), &rowP);
  RegionId colR = fb.enterSubRegion(RegionKind::RangeBody, std::span<const FnParam>(&ivSpec, 1), &colP);
  RegionId kR = fb.enterSubRegion(RegionKind::ReduceBody, std::span<const FnParam>(&ivSpec, 1), &kP);
  UOpId rowK = fb.emitAlu(AluOp::Mul, Ty::i64(), {rowP[0], dimK});
  UOpId idxA = fb.emitAlu(AluOp::Add, Ty::i64(), {rowK, kP[0]});
  UOpId kN = fb.emitAlu(AluOp::Mul, Ty::i64(), {kP[0], dimN});
  UOpId idxB = fb.emitAlu(AluOp::Add, Ty::i64(), {kN, colP[0]});
  UOpId aVal = fb.emitStmt(Op::Load, Ty::f32(), {matA, idxA}, ArgPayload::makeLoad(LoadMode::Borrow));
  UOpId bVal = fb.emitStmt(Op::Load, Ty::f32(), {matB, idxB}, ArgPayload::makeLoad(LoadMode::Borrow));
  UOpId prod = fb.emitAlu(AluOp::FMul, Ty::f32(), {aVal, bVal});
  fb.finishSubRegion(fb.emitTerm(Op::Return, {prod}, ArgPayload::none()));

  UOpId zf = fb.emitConst(ConstVal::f64(0.0), Ty::f32());
  UOpId dot = fb.emitStmt(Op::Reduce, Ty::f32(), {dimK, zf}, ArgPayload::makeReduce(AcOp::Add, kR));
  UOpId rowN = fb.emitAlu(AluOp::Mul, Ty::i64(), {rowP[0], dimN});
  UOpId idxC = fb.emitAlu(AluOp::Add, Ty::i64(), {rowN, colP[0]});
  fb.emitStmt(Op::Store, Ty::unit(), {matC, idxC, dot}, ArgPayload::makeStore(StoreMode::Raw));
  UOpId cu = fb.emitConst(ConstVal::unit());
  fb.finishSubRegion(fb.emitTerm(Op::Return, {cu}, ArgPayload::none()));

  fb.emitStmt(Op::Range, Ty::unit(), {dimN}, ArgPayload::makeRange(AxisKind::Loop, colR));
  UOpId ru = fb.emitConst(ConstVal::unit());
  fb.finishSubRegion(fb.emitTerm(Op::Return, {ru}, ArgPayload::none()));

  fb.emitStmt(Op::Range, Ty::unit(), {dimM}, ArgPayload::makeRange(AxisKind::Loop, rowR));
  UOpId u = fb.emitConst(ConstVal::unit());
  mod.fns.push_back(fb.finish(fb.emitTerm(Op::Return, {u}, ArgPayload::none())));
  return mod;
}

} // namespace idr::tst
