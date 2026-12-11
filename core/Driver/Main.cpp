// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Thin idris-llvm codegen backend driver (LLVM 24, Metal M6, PTX sm_86).
// All middle-end optimization passes live in pure Idris 2 (compiler/uop/).

#include "Arrays.h"
#include "Driver/Cli.h"
#include "EmitLLVM.h"
#include "EmitMetal.h"
#include "EmitPTX.h"
#include "Layout.h"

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

int writeOrFail(const std::string &path, const char *data, size_t len, bool allowStdout) {
  if (allowStdout && (path.empty() || path == "-")) {
    if (len > 0) std::cout.write(data, static_cast<std::streamsize>(len));
    return 0;
  }
  std::ofstream out(path, std::ios::binary | std::ios::trunc);
  if (!out) return fail("cannot write output file: " + path);
  if (len > 0) out.write(data, static_cast<std::streamsize>(len));
  return out ? 0 : fail("write failed for: " + path);
}

int emitTextOrFail(const std::string &path, std::string_view text) {
  return writeOrFail(path, text.data(), text.size(), true);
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

  if (cli.verifyInput) {
    const Phase ph = (cli.emit == EmitKind::Metal || cli.emit == EmitKind::Ptx) ? Phase::PreDefunc : Phase::PostFrames;
    if (auto err = verifyModule(mod, ph)) {
      std::cerr << "idris-llvm: verify failed: " << *err << "\n";
      return 1;
    }
  }

  const LayoutTable layouts = computeLayouts(mod, target);
  if (cli.dumpLayout) dumpLayoutTable(std::cerr, layouts);

  if (cli.emit == EmitKind::Uir) return emitTextOrFail(cli.outputPath, printModule(mod));
  if (cli.emit == EmitKind::Metal || cli.emit == EmitKind::Ptx) {
    const bool isMetal = (cli.emit == EmitKind::Metal);
    const HwTarget gpuT = (target.backend == (isMetal ? BackendKind::Metal : BackendKind::PTX))
                              ? target : hwTargetFor(isMetal ? TargetId::MetalM6 : TargetId::PtxSm86);
    const std::vector<GpuKernelSpec> kernels = extractGpuKernels(mod, gpuT);
    if (cli.showStats) std::cerr << describeHwTarget(gpuT) << "gpuKernels=" << kernels.size() << "\n";
    if (isMetal) {
      auto mRes = emitMetal(mod, kernels, gpuT);
      if (!mRes) return fail(mRes.error());
      if (int rc = emitTextOrFail(cli.outputPath, mRes->mslSource); rc != 0) return rc;
      if (cli.runMetal) { if (auto r = runLiveMetalDemo(cli.demo, *mRes); !r) return fail(r.error()); }
      return 0;
    }
    auto pRes = emitPTX(mod, kernels, gpuT);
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
    std::cerr << describeHwTarget(target)
              << "llvm: maxFrame=" << llvmRes->maxFrameBytes << "B maxStack=" << llvmRes->maxStackBytes << "B\n";
  if (cli.emit == EmitKind::Llvm || cli.emit == EmitKind::Asm)
    return emitTextOrFail(cli.outputPath, cli.emit == EmitKind::Llvm ? llvmRes->llvmIr : llvmRes->asmText);
  auto writeObj = [&](const std::string &p) {
    return writeOrFail(p, reinterpret_cast<const char *>(llvmRes->objectBytes.data()),
                       llvmRes->objectBytes.size(), false);
  };
  if (cli.emit == EmitKind::Obj) return writeObj(cli.outputPath.empty() ? "a.o" : cli.outputPath);
  const std::string exeOut = cli.outputPath.empty() ? "a.out" : cli.outputPath, tmpObj = exeOut + ".tmp.o";
  if (int rc = writeObj(tmpObj); rc != 0) return rc;
  auto linkRes = linkExecutable(tmpObj, exeOut, emitOpts, llvmRes->maxStackBytes, llvmRes->maxFrameBytes);
  std::error_code rmEc;
  std::filesystem::remove(tmpObj, rmEc);
  return linkRes ? 0 : fail(linkRes.error());
}
