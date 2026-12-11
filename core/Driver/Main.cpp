// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Clean idris-llvm CLI driver entrypoint over the closed UOp IR pipeline.

#include "Arrays.h"
#include "Defunc.h"
#include "Driver/Cli.h"
#include "EmitLLVM.h"
#include "EmitMetal.h"
#include "EmitPTX.h"
#include "Layout.h"
#include "Memory.h"
#include "Rewrite.h"
#include "Tail.h"

#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#ifndef IDRIS_LLVM_DEFAULT_CLANG
#define IDRIS_LLVM_DEFAULT_CLANG ""
#endif
#ifndef IDRIS_LLVM_DEFAULT_RT
#define IDRIS_LLVM_DEFAULT_RT ""
#endif
#ifndef IDRIS_LLVM_DEFAULT_RT_CHECKED
#define IDRIS_LLVM_DEFAULT_RT_CHECKED ""
#endif
#ifndef IDRIS_LLVM_DEFAULT_GMP
#define IDRIS_LLVM_DEFAULT_GMP ""
#endif

namespace {

using namespace idr;

int fail(std::string_view msg) { std::cerr << "idris-llvm: error: " << msg << "\n"; return 1; }

Result<std::vector<uint8_t>> readBinaryFile(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  if (!in) return std::unexpected("cannot open input file: " + path);
  return std::vector<uint8_t>((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
}

Result<void> writeBytes(const std::string &path, const char *data, size_t len, bool allowStdout) {
  if (allowStdout && (path.empty() || path == "-")) {
    if (len > 0) std::cout.write(data, static_cast<std::streamsize>(len));
    return {};
  }
  std::ofstream out(path, std::ios::binary | std::ios::trunc);
  if (!out) return std::unexpected("cannot write output file: " + path);
  if (len > 0) out.write(data, static_cast<std::streamsize>(len));
  return out ? Result<void>{} : std::unexpected("write failed for: " + path);
}

int emitTextOrFail(const std::string &path, std::string_view text) {
  auto w = writeBytes(path, text.data(), text.size(), true);
  return w ? 0 : fail(w.error());
}

} // namespace

int main(int argc, char **argv) {
  using namespace idr;
  using namespace idr::drv;

  auto cliRes = parseCli(argc, argv);
  if (!cliRes) return fail(cliRes.error());
  const CliOptions &cli = *cliRes;
  const HwTarget target = (cli.targetId == TargetId::Host) ? hostHwTarget() : hwTargetFor(cli.targetId);
  switch (cli.query) {
  case QueryKind::Help: printUsage(std::cout); return 0;
  case QueryKind::CpuFlags: std::cout << cpuFlagsForTarget(target) << "\n"; return 0;
  case QueryKind::TargetTriple: std::cout << target.triple << "\n"; return 0;
  case QueryKind::LinkFlags:
    std::cout << linkFlagsForTarget(target)
              << (std::string_view(IDRIS_LLVM_DEFAULT_GMP).empty() ? "" : std::string(" ") + IDRIS_LLVM_DEFAULT_GMP)
              << "\n";
    return 0;
  case QueryKind::None: break;
  }

  UIRModule mod;
  if (cli.demo != DemoKind::None) mod = buildDemo(cli.demo);
  else {
    auto raw = readBinaryFile(cli.inputPath);
    if (!raw) return fail(raw.error());
    auto dec = decodeAnyUIR(*raw);
    if (!dec) return fail("decode failed: " + dec.error());
    mod = std::move(*dec);
  }

  auto checkStage = [&](std::string_view stage, Phase ph) -> bool {
    if (!cli.verifyEveryPass) return true;
    if (auto err = verifyModule(mod, ph)) {
      std::cerr << "idris-llvm: verify failed after " << stage << ": " << *err << "\n";
      return false;
    }
    return true;
  };
  if (!checkStage("input", Phase::PreDefunc)) return 1;

  DefuncStats ds{}; RewriteStats rs{}; ArraysResult arr{}; MemoryStats ms{}; TailStats ts{};
  if (!cli.skip.defunc) { ds = defunctionalizeModule(mod); if (!checkStage("defunc", Phase::PostDefunc)) return 1; }
  if (!cli.skip.rewrite) { rs = rewriteModule(mod); if (!checkStage("rewrite", cli.skip.defunc ? Phase::PreDefunc : Phase::PostDefunc)) return 1; }
  if (!cli.skip.arrays) { arr = runArraysAndRangeify(mod, target); if (!checkStage("arrays", cli.skip.defunc ? Phase::PreDefunc : Phase::PostArrays)) return 1; }
  const LayoutTable layouts = computeLayouts(mod, target);
  if (cli.dumpLayout) dumpLayoutTable(std::cerr, layouts);
  if (!cli.skip.memory && target.backend == BackendKind::LLVM) {
    ms = runMemoryPass(mod, layouts);
    if (!ms.refusalError.empty()) { std::cerr << ms.refusalError << "\n"; return 3; }
    if (!checkStage("memory", Phase::PostMemory)) return 1;
  }
  if (!cli.skip.tail && target.backend == BackendKind::LLVM) {
    ts = runTailAndFramePass(mod, layouts);
    if (!checkStage("tail", Phase::PostFrames)) return 1;
  }

  if (cli.showStats)
    std::cerr << describeHwTarget(target)
              << "stats: defunc(lam=" << ds.lambdasLowered << ",app=" << ds.appliesDispatched
              << ") rewrite(fold=" << rs.folded << ",cse=" << rs.csed
              << ",guard=" << rs.guardsEliminated << ",dce=" << rs.dced
              << ") arrays(tiled=" << arr.rangeLoopsTiled << ",gpuKernels=" << arr.gpuKernelsExtracted
              << ") memory(borrow=" << ms.borrowParams << ",dup=" << ms.dupsInserted
              << ",drop=" << ms.dropsInserted << ",reset=" << ms.resetsInserted << ",reuse=" << ms.reusesPaired
              << ") tail(musttail=" << ts.tailCallsMarked << ",trmc=" << ts.trmcLoopsLowered
              << ",frames=" << ts.frameCyclesFound << ")\n";

  if (cli.emit == EmitKind::Uir) return emitTextOrFail(cli.outputPath, printModule(mod));
  if (cli.emit == EmitKind::Metal || cli.emit == EmitKind::Ptx) {
    const bool isMetal = (cli.emit == EmitKind::Metal);
    HwTarget gpuT = (target.backend == (isMetal ? BackendKind::Metal : BackendKind::PTX))
                        ? target : hwTargetFor(isMetal ? TargetId::MetalM6 : TargetId::PtxSm86);
    if (arr.gpuKernels.empty() && !cli.skip.arrays) arr = runArraysAndRangeify(mod, gpuT);
    if (isMetal) {
      auto mRes = emitMetal(mod, arr.gpuKernels, gpuT);
      if (!mRes) return fail(mRes.error());
      if (int rc = emitTextOrFail(cli.outputPath, mRes->mslSource); rc != 0) return rc;
      if (cli.runMetal) { if (auto r = runLiveMetalDemo(cli.demo, *mRes); !r) return fail(r.error()); }
      return 0;
    }
    auto pRes = emitPTX(mod, arr.gpuKernels, gpuT);
    return pRes ? emitTextOrFail(cli.outputPath, pRes->ptxSource) : fail(pRes.error());
  }

  LlvmEmitOptions emitOpts{
      .target = target, .checkedRuntime = cli.checkedRuntime, .optimize = cli.optimize,
      .emitIr = (cli.emit == EmitKind::Llvm),
      .emitAsm = (cli.emit == EmitKind::Asm),
      .emitObject = (cli.emit == EmitKind::Obj || cli.emit == EmitKind::Exe),
      .emitNvptxIr = (target.backend == BackendKind::PTX),
      .programName = cli.outputPath.empty() ? std::string("a.out")
                                            : std::filesystem::path(cli.outputPath).filename().string(),
      .runtimeArchivePath = cli.checkedRuntime ? IDRIS_LLVM_DEFAULT_RT_CHECKED : IDRIS_LLVM_DEFAULT_RT,
      .clangPath = IDRIS_LLVM_DEFAULT_CLANG, .gmpArchivePath = IDRIS_LLVM_DEFAULT_GMP,
  };
  auto llvmRes = emitLLVM(mod, layouts, emitOpts);
  if (!llvmRes) return fail(llvmRes.error());
  if (cli.showStats)
    std::cerr << "llvm: maxFrame=" << llvmRes->maxFrameBytes << "B maxStack=" << llvmRes->maxStackBytes << "B\n";
  if (cli.emit == EmitKind::Llvm) return emitTextOrFail(cli.outputPath, llvmRes->llvmIr);
  if (cli.emit == EmitKind::Asm) return emitTextOrFail(cli.outputPath, llvmRes->asmText);
  auto writeObj = [&](const std::string &p) {
    return writeBytes(p, reinterpret_cast<const char *>(llvmRes->objectBytes.data()),
                      llvmRes->objectBytes.size(), false);
  };
  if (cli.emit == EmitKind::Obj) {
    auto w = writeObj(cli.outputPath.empty() ? "a.o" : cli.outputPath);
    return w ? 0 : fail(w.error());
  }
  std::string exeOut = cli.outputPath.empty() ? "a.out" : cli.outputPath, tmpObj = exeOut + ".tmp.o";
  if (auto w = writeObj(tmpObj); !w) return fail(w.error());
  auto linkRes = linkExecutable(tmpObj, exeOut, emitOpts, llvmRes->maxStackBytes, llvmRes->maxFrameBytes);
  std::error_code rmEc;
  std::filesystem::remove(tmpObj, rmEc);
  return linkRes ? 0 : fail(linkRes.error());
}
