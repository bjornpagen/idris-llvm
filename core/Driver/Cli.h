// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Driver CLI options, target query helpers, GPU demos, and Metal verification.
#ifndef IDR_DRIVER_CLI_H
#define IDR_DRIVER_CLI_H

#include "EmitMetal.h"
#include "Layout.h"
#include "Target/HwTarget.h"
#include "UOp.h"

#include <cstdint>
#include <iosfwd>
#include <string>

namespace idr::drv {

enum class EmitKind : uint8_t { Exe, Obj, Llvm, Asm, Uir, Metal, Ptx };
enum class DemoKind : uint8_t { None, GpuSaxpy, GpuReduce, GpuGemm };
enum class QueryKind : uint8_t { None, Help, CpuFlags, TargetTriple, LinkFlags };

struct SkipPasses { bool rewrite = false, defunc = false, arrays = false, memory = false, tail = false; };

struct CliOptions {
  std::string inputPath, outputPath;
  DemoKind demo = DemoKind::None;
  TargetId targetId = TargetId::Host;
  EmitKind emit = EmitKind::Exe;
  QueryKind query = QueryKind::None;
  bool emitExplicit = false, checkedRuntime = false, verifyEveryPass = false;
  bool runMetal = false, showStats = false, dumpLayout = false, optimize = true;
  SkipPasses skip;
};

void printUsage(std::ostream &os);
std::string cpuFlagsForTarget(const HwTarget &target);
std::string linkFlagsForTarget(const HwTarget &target);
Result<CliOptions> parseCli(int argc, char **argv);
void dumpLayoutTable(std::ostream &os, const LayoutTable &lt);
UIRModule buildDemo(DemoKind dk);
Result<void> runLiveMetalDemo(DemoKind demo, const MetalEmitResult &metalRes);

} // namespace idr::drv

#endif // IDR_DRIVER_CLI_H
