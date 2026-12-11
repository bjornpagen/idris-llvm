// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// LLVM target setup, O3 optimization pipeline, assembly/object code emission,
// static stack-depth computation, and static PIE linking via lld.

#include "Emit/LLVM/Emitter.h"

#include "llvm/Analysis/CGSCCPassManager.h"
#include "llvm/Analysis/LoopAnalysisManager.h"
#include "llvm/IR/DiagnosticHandler.h"
#include "llvm/IR/DiagnosticInfo.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/PassManager.h"
#include "llvm/IR/Verifier.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/CodeGen.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Program.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Target/TargetOptions.h"
#include "llvm/TargetParser/Host.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/Transforms/Utils/Cloning.h"

#include <cstring>
#include <memory>
#include <mutex>

namespace idr {

namespace {

void initializeLlvmTargetsOnce() {
  static std::once_flag once;
  std::call_once(once, [] {
    LLVMInitializeAArch64TargetInfo(); LLVMInitializeAArch64Target();
    LLVMInitializeAArch64TargetMC();   LLVMInitializeAArch64AsmPrinter(); LLVMInitializeAArch64AsmParser();
    LLVMInitializeX86TargetInfo();     LLVMInitializeX86Target();
    LLVMInitializeX86TargetMC();       LLVMInitializeX86AsmPrinter();     LLVMInitializeX86AsmParser();
#ifdef IDRIS_LLVM_HAS_NVPTX
    LLVMInitializeNVPTXTargetInfo();   LLVMInitializeNVPTXTarget();
    LLVMInitializeNVPTXTargetMC();     LLVMInitializeNVPTXAsmPrinter();
#endif
  });
}

class StackSizeHandler final : public llvm::DiagnosticHandler {
public:
  bool handleDiagnostics(const llvm::DiagnosticInfo &di) override {
    if (const auto *sz = llvm::dyn_cast<llvm::DiagnosticInfoStackSize>(&di)) {
      uint64_t bytes = sz->getStackSize();
      frameByFn[sz->getFunction().getName().str()] = bytes;
      maxFrame = std::max(maxFrame, bytes);
      return true;
    }
    return false;
  }
  std::unordered_map<std::string, uint64_t> frameByFn;
  uint64_t maxFrame = 0;
};

Result<void> verifyLlvmModule(const llvm::Module &m, const char *stage) {
  std::string msg;
  llvm::raw_string_ostream os(msg);
  if (llvm::verifyModule(m, &os))
    return std::unexpected(std::string("LLVM IR verification failed (") + stage + "): " + msg);
  return {};
}

std::string resolveTripleStr(const LlvmEmitOptions &opts, bool allowNvptx) {
  if (allowNvptx && opts.emitNvptxIr) return "nvptx64-nvidia-cuda";
  return !opts.target.triple.empty() ? std::string(opts.target.triple) : llvm::sys::getDefaultTargetTriple();
}

std::unique_ptr<llvm::TargetMachine> makeTargetMachine(const llvm::Triple &triple, std::string_view cpu,
                                                       std::string_view feat, bool opt,
                                                       bool fnDataSections, std::string &targetErr) {
  const llvm::Target *t = llvm::TargetRegistry::lookupTarget(triple, targetErr);
  if (!t) return nullptr;
  llvm::TargetOptions topts;
  topts.FunctionSections = topts.DataSections = fnDataSections;
  return std::unique_ptr<llvm::TargetMachine>(t->createTargetMachine(
      triple, cpu, feat, topts, llvm::Reloc::PIC_, std::nullopt,
      opt ? llvm::CodeGenOptLevel::Aggressive : llvm::CodeGenOptLevel::Default));
}

Result<llvm::SmallVector<char, 0>> emitCodeBuffer(llvm::TargetMachine &tm, llvm::Module &m,
                                                  llvm::CodeGenFileType ft, const std::string &label) {
  llvm::SmallVector<char, 0> buf;
  llvm::raw_svector_ostream os(buf);
  llvm::legacy::PassManager pm;
  if (tm.addPassesToEmitFile(pm, os, nullptr, ft))
    return std::unexpected("TargetMachine cannot emit code for " + label);
  pm.run(m);
  return buf;
}

uint64_t computeMaxStackBytes(const llvm::Module &llvmMod,
                              const std::unordered_map<std::string, uint64_t> &frames,
                              uint64_t redZoneBytes, bool hasFrameStackCycle) {
  std::vector<const llvm::Function *> fns;
  std::unordered_map<const llvm::Function *, size_t> fnIndex;
  for (const llvm::Function &fn : llvmMod)
    if (!fn.isDeclaration()) { fnIndex[&fn] = fns.size(); fns.push_back(&fn); }
  const size_t n = fns.size();
  std::vector<uint64_t> selfFrame(n, 0);
  std::vector<std::vector<std::pair<size_t, bool>>> edges(n);
  for (size_t i = 0; i < n; ++i) {
    if (auto it = frames.find(fns[i]->getName().str()); it != frames.end()) selfFrame[i] = it->second;
    for (const llvm::Instruction &inst : llvm::instructions(*fns[i])) {
      const auto *call = llvm::dyn_cast<llvm::CallBase>(&inst);
      if (!call || !call->getCalledFunction()) continue;
      if (auto cit = fnIndex.find(call->getCalledFunction()); cit != fnIndex.end()) {
        const auto *ci = llvm::dyn_cast<llvm::CallInst>(call);
        edges[i].push_back({cit->second, ci && ci->isMustTailCall()});
      }
    }
  }
  bool hasNonTailCycle = hasFrameStackCycle;
  if (!hasNonTailCycle && n > 0) {
    std::vector<uint8_t> color(n, 0u);
    std::vector<std::pair<size_t, size_t>> dfs;
    for (size_t start = 0; start < n && !hasNonTailCycle; ++start) {
      if (color[start] != 0u) continue;
      color[start] = 1u; dfs.push_back({start, 0u});
      while (!dfs.empty() && !hasNonTailCycle) {
        auto &[u, ei] = dfs.back();
        if (ei < edges[u].size()) {
          const auto [callee, isMustTail] = edges[u][ei++];
          if (isMustTail) continue;
          if (color[callee] == 1u) { hasNonTailCycle = true; break; }
          if (color[callee] == 0u) { color[callee] = 1u; dfs.push_back({callee, 0u}); }
        } else { color[u] = 2u; dfs.pop_back(); }
      }
    }
  }
  if (hasNonTailCycle) return 8ULL * 1024ULL * 1024ULL;
  std::vector<uint64_t> depth = selfFrame;
  for (size_t iter = 0; iter < n; ++iter) {
    bool changed = false;
    for (size_t i = 0; i < n; ++i)
      for (auto [callee, isMustTail] : edges[i])
        if (uint64_t cand = isMustTail ? depth[callee] : (selfFrame[i] + depth[callee]); cand > depth[i]) {
          depth[i] = cand; changed = true;
        }
    if (!changed) break;
  }
  uint64_t worst = 0;
  for (uint64_t d : depth) worst = std::max(worst, d);
  return worst + redZoneBytes;
}

} // namespace

Result<LlvmEmitResult> emitLLVM(const UIRModule &mod, const LayoutTable &layouts, const LlvmEmitOptions &opts) {
  initializeLlvmTargetsOnce();
  llvm::LLVMContext ctx;
  auto stackHandler = std::make_unique<StackSizeHandler>();
  StackSizeHandler *stackHandlerPtr = stackHandler.get();
  ctx.setDiagnosticHandler(std::move(stackHandler));

  llvm::Module llvmMod(opts.programName.empty() ? "idris_module" : opts.programName, ctx);
  std::string tripleStr = resolveTripleStr(opts, true);
  llvm::Triple triple(tripleStr);
  llvmMod.setTargetTriple(triple);

  std::string targetErr;
  auto tm = makeTargetMachine(triple, opts.emitNvptxIr ? std::string_view("sm_86") : opts.target.cpu,
                              opts.emitNvptxIr ? std::string_view("+ptx80") : opts.target.features,
                              opts.optimize, !opts.target.isDarwin && !opts.emitNvptxIr, targetErr);
  if (tm) llvmMod.setDataLayout(tm->createDataLayout());
  else if (opts.emitNvptxIr) llvmMod.setDataLayout("e-i64:64-i128:128-v16:16-v32:32-n16:32:64");
  else if (!opts.target.dataLayout.empty()) llvmMod.setDataLayout(opts.target.dataLayout);
  if ((opts.emitAsm || opts.emitObject) && !tm)
    return std::unexpected("LLVM has no target backend for triple '" + tripleStr + "': " + targetErr);

  ll::LlvmEmitter emitter(mod, layouts, opts, ctx, llvmMod);
  if (auto res = emitter.emitAll(); !res) return std::unexpected(res.error());
  if (auto v = verifyLlvmModule(llvmMod, "pre-O3"); !v) return std::unexpected(v.error());

  if (opts.optimize && tm) {
    llvm::LoopAnalysisManager lam; llvm::FunctionAnalysisManager fam;
    llvm::CGSCCAnalysisManager cgam; llvm::ModuleAnalysisManager mam;
    llvm::PipelineTuningOptions pto;
    pto.LoopVectorization = pto.SLPVectorization = pto.LoopUnrolling = true;
    llvm::PassBuilder pb(ctx, tm.get(), pto);
    pb.registerModuleAnalyses(mam); pb.registerCGSCCAnalyses(cgam);
    pb.registerFunctionAnalyses(fam); pb.registerLoopAnalyses(lam);
    pb.crossRegisterProxies(lam, fam, cgam, mam);
    pb.buildPerModuleDefaultPipeline(llvm::OptimizationLevel::O3).run(llvmMod, mam);
    if (auto v = verifyLlvmModule(llvmMod, "post-O3"); !v) return std::unexpected(v.error());
  }

  LlvmEmitResult out;
  { llvm::raw_string_ostream irOs(out.llvmIr); llvmMod.print(irOs, nullptr); }
  if (opts.emitAsm) {
    std::unique_ptr<llvm::Module> asmMod = opts.emitObject ? llvm::CloneModule(llvmMod) : nullptr;
    auto buf = emitCodeBuffer(*tm, asmMod ? *asmMod : llvmMod, llvm::CodeGenFileType::AssemblyFile, tripleStr);
    if (!buf) return std::unexpected(buf.error());
    out.asmText.assign(buf->data(), buf->size());
  }
  if (opts.emitObject) {
    auto buf = emitCodeBuffer(*tm, llvmMod, llvm::CodeGenFileType::ObjectFile, tripleStr);
    if (!buf) return std::unexpected(buf.error());
    out.objectBytes.resize(buf->size());
    if (!buf->empty()) std::memcpy(out.objectBytes.data(), buf->data(), buf->size());
  }

  bool hasFrameStackCycle = false;
  for (const FnGraph &fg : mod.fns)
    for (const UOpNode &nd : fg.nodes)
      if ((nd.flags & NF_FRAME_STACK) != 0u) { hasFrameStackCycle = true; break; }
  out.maxFrameBytes = stackHandlerPtr->maxFrame;
  out.maxStackBytes = computeMaxStackBytes(llvmMod, stackHandlerPtr->frameByFn, opts.target.redZoneBytes, hasFrameStackCycle);
  return out;
}

Result<void> linkExecutable(std::string_view objPath, std::string_view outExePath,
                            const LlvmEmitOptions &opts, uint64_t maxStackBytes, uint64_t maxFrameBytes) {
  initializeLlvmTargetsOnce();
  if (opts.clangPath.empty() || opts.runtimeArchivePath.empty())
    return std::unexpected("linkExecutable: clangPath and runtimeArchivePath are required");

  std::string tripleStr = resolveTripleStr(opts, false), targetErr;
  llvm::Triple triple(tripleStr);
  auto tm = makeTargetMachine(triple, opts.target.cpu, opts.target.features, false, false, targetErr);
  if (!tm) return std::unexpected("linkExecutable: target machine failed: " + targetErr);

  std::string builtObjPath = std::string(objPath) + ".built.o";
  {
    llvm::LLVMContext ctx;
    llvm::Module builtMod("idris_rt_program_built", ctx);
    builtMod.setTargetTriple(triple);
    builtMod.setDataLayout(tm->createDataLayout());

    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx), *i64Ty = llvm::Type::getInt64Ty(ctx);
    llvm::PointerType *ptrTy = llvm::PointerType::getUnqual(ctx);
    std::string progName = opts.programName.empty() ? std::string("a.out") : opts.programName;
    llvm::Constant *nameArr = llvm::ConstantDataArray::getRaw(progName, progName.size(), i8Ty);
    auto *nameGv = new llvm::GlobalVariable(builtMod, nameArr->getType(), true,
                                            llvm::GlobalValue::PrivateLinkage, nameArr, "__idris_prog_name");
    nameGv->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);

    uint64_t stackBytes = std::max<uint64_t>(maxStackBytes + opts.target.redZoneBytes + 65536ULL, 65536ULL);
    uint64_t frameBytes = std::max<uint64_t>(maxFrameBytes, 4096ULL);
    llvm::StructType *builtTy = llvm::StructType::get(ctx, {i64Ty, i64Ty, i64Ty, ptrTy, i64Ty});
    llvm::Constant *init = llvm::ConstantStruct::get(
        builtTy, {llvm::ConstantInt::get(i64Ty, stackBytes), llvm::ConstantInt::get(i64Ty, frameBytes),
                  llvm::ConstantInt::get(i64Ty, 65536ULL), nameGv, llvm::ConstantInt::get(i64Ty, progName.size())});
    (new llvm::GlobalVariable(builtMod, builtTy, true, llvm::GlobalValue::ExternalLinkage, init,
                              "idris_rt_program_built"))->setAlignment(llvm::Align(8));

    auto buf = emitCodeBuffer(*tm, builtMod, llvm::CodeGenFileType::ObjectFile, builtObjPath);
    if (!buf) return std::unexpected("linkExecutable: " + buf.error());
    std::error_code ec;
    llvm::raw_fd_ostream outStream(builtObjPath, ec, llvm::sys::fs::OF_None);
    if (ec) return std::unexpected("linkExecutable: cannot write " + builtObjPath + ": " + ec.message());
    outStream.write(buf->data(), buf->size());
    outStream.flush();
  }

  std::vector<std::string> args = {opts.clangPath, "--target=" + tripleStr, "-fuse-ld=lld",
                                   std::string(objPath), builtObjPath, opts.runtimeArchivePath};
  if (!opts.gmpArchivePath.empty()) args.push_back(opts.gmpArchivePath);
  args.push_back(opts.target.isDarwin ? "-Wl,-dead_strip" : "-Wl,--gc-sections");
  args.push_back("-o"); args.emplace_back(outExePath);

  std::vector<llvm::StringRef> argv(args.begin(), args.end());
  std::string execErr;
  bool execFailed = false;
  int rc = llvm::sys::ExecuteAndWait(opts.clangPath, argv, std::nullopt, {}, 0, 0, &execErr, &execFailed);
  llvm::sys::fs::remove(builtObjPath);
  if (execFailed || rc != 0)
    return std::unexpected("linkExecutable: linker failed (status " + std::to_string(rc) + ")" +
                           (execErr.empty() ? "" : ": " + execErr));
  return {};
}

} // namespace idr
