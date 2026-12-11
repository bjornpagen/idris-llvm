// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Direct llvm::IRBuilder lowering from the closed 45-op UOp IR to LLVM IR,
// assembly, and native object code (Apple Silicon M6/Host, AMD Zen 3, Linux
// arm64, and NVPTX sm_86), plus static PIE linking via pinned clang + lld.
#ifndef IDR_EMIT_LLVM_H
#define IDR_EMIT_LLVM_H

#include "Layout.h"
#include "Target/HwTarget.h"
#include "UOp.h"

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace idr {

struct LlvmEmitOptions {
  HwTarget target;
  bool checkedRuntime = false;
  bool optimize = true;
  bool emitIr = true;
  bool emitAsm = false;
  bool emitObject = false;
  bool emitNvptxIr = false;
  std::string programName = "a.out";
  std::string runtimeArchivePath;
  std::string clangPath;
  std::string gmpArchivePath;
};

struct LlvmEmitResult {
  std::string llvmIr;
  std::string asmText;
  std::vector<uint8_t> objectBytes;
  uint64_t maxStackBytes = 0;
  uint64_t maxFrameBytes = 0;
};

Result<LlvmEmitResult> emitLLVM(const UIRModule &mod,
                                const LayoutTable &layouts,
                                const LlvmEmitOptions &opts);

Result<void> linkExecutable(std::string_view objPath,
                            std::string_view outExePath,
                            const LlvmEmitOptions &opts,
                            uint64_t maxStackBytes,
                            uint64_t maxFrameBytes);

} // namespace idr

#endif // IDR_EMIT_LLVM_H
