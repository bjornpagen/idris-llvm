// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// CLI argument parsing, usage help, target flag queries, and layout dumping.

#include "Driver/Cli.h"

#include <array>
#include <optional>
#include <ostream>
#include <string_view>
#include <utility>

namespace idr::drv {

namespace {

template <class T, size_t N>
std::optional<T> lookup(const std::array<std::pair<std::string_view, T>, N> &tab, std::string_view k) {
  for (const auto &[name, val] : tab) if (name == k) return val;
  return std::nullopt;
}

std::optional<std::string_view> strip(std::string_view s, std::string_view p) {
  return s.starts_with(p) ? std::optional(s.substr(p.size())) : std::nullopt;
}

constexpr std::array<std::pair<std::string_view, EmitKind>, 7> kEmitNames = {{
    {"exe", EmitKind::Exe}, {"obj", EmitKind::Obj}, {"llvm", EmitKind::Llvm}, {"asm", EmitKind::Asm},
    {"uir", EmitKind::Uir}, {"metal", EmitKind::Metal}, {"ptx", EmitKind::Ptx},
}};
constexpr std::array<std::pair<std::string_view, DemoKind>, 3> kDemoNames = {{
    {"gpu_saxpy", DemoKind::GpuSaxpy}, {"gpu_reduce", DemoKind::GpuReduce}, {"gpu_gemm", DemoKind::GpuGemm},
}};
constexpr std::array<std::pair<std::string_view, bool SkipPasses::*>, 5> kSkipFlags = {{
    {"rewrite", &SkipPasses::rewrite}, {"defunc", &SkipPasses::defunc}, {"arrays", &SkipPasses::arrays},
    {"memory", &SkipPasses::memory}, {"tail", &SkipPasses::tail},
}};
constexpr std::array<std::pair<std::string_view, QueryKind>, 3> kQueryFlags = {{
    {"--print-cpu-flags", QueryKind::CpuFlags}, {"--print-target-triple", QueryKind::TargetTriple},
    {"--print-link-flags", QueryKind::LinkFlags},
}};
struct BoolOpt { std::string_view flag; bool CliOptions::*field; bool val; };
constexpr std::array<BoolOpt, 6> kBoolFlags = {{
    {"--checked", &CliOptions::checkedRuntime, true}, {"--verify", &CliOptions::verifyEveryPass, true},
    {"--run-metal", &CliOptions::runMetal, true},     {"--stats", &CliOptions::showStats, true},
    {"--dump-layout", &CliOptions::dumpLayout, true}, {"--no-opt", &CliOptions::optimize, false},
}};
constexpr std::array<std::string_view, 4> kSumKindNames = {{"ZeroWord", "Single", "Niched", "Tagged"}};

} // namespace

void printUsage(std::ostream &os) {
  os << "Usage: idris-llvm [options] [<input.uir> | --demo=<name>]\n\nOptions:\n"
        "  --demo=<gpu_saxpy|gpu_reduce|gpu_gemm>\n"
        "  --target=<host|apple-m6|zen3|metal-m6|ptx-sm86|aarch64-linux-16k|aarch64-linux-4k>\n"
        "  --emit=<exe|obj|llvm|asm|uir|metal|ptx>\n"
        "  -o <path>                     Output file path\n"
        "  --checked                     Link libidris_rt_checked.a (leak/UAF checks)\n"
        "  --verify                      Run UOp verifier after every pass\n"
        "  --skip-pass=<pass>            Skip rewrite|defunc|arrays|memory|tail (repeatable)\n"
        "  --run-metal                   Execute emitted Metal kernel live on Apple GPU\n"
        "  --no-opt                      Disable LLVM O3 optimization\n"
        "  --stats                       Print pass statistics, layout, and stack sizes\n"
        "  --dump-layout                 Print DMP pointer-first and niche ADT layouts\n"
        "  --print-cpu-flags             Print target clang CPU flags and exit\n"
        "  --print-target-triple         Print target LLVM triple and exit\n"
        "  --print-link-flags            Print target linker flags and exit\n"
        "  --help                        Show this help message\n";
}

std::string cpuFlagsForTarget(const HwTarget &target) {
  switch (target.id) {
  case TargetId::Host: return target.isDarwin ? "-mcpu=apple-m1+nossbs" : ("-mcpu=" + std::string(target.cpu));
  case TargetId::AppleM6: return "-mcpu=apple-m4";
  case TargetId::Zen3: return "-march=znver3";
  case TargetId::Arm64Linux16K: return "-mcpu=cortex-a76";
  case TargetId::Arm64Linux4K: return "-mcpu=generic";
  case TargetId::MetalM6: case TargetId::PtxSm86: return "-mcpu=" + std::string(target.cpu);
  }
  return "-mcpu=generic";
}

std::string linkFlagsForTarget(const HwTarget &target) {
  return "--target=" + std::string(target.triple) + " -fuse-ld=lld " +
         (target.isDarwin ? "-Wl,-dead_strip" : "-Wl,--gc-sections");
}

Result<CliOptions> parseCli(int argc, char **argv) {
  CliOptions opts;
  for (int i = 1; i < argc; ++i) {
    std::string_view arg(argv[i]);
    if (arg == "--help" || arg == "-h") { opts.query = QueryKind::Help; return opts; }
    if (auto q = lookup(kQueryFlags, arg)) { opts.query = *q; continue; }
    bool matched = false;
    for (const auto &bf : kBoolFlags)
      if (arg == bf.flag) { opts.*(bf.field) = bf.val; matched = true; break; }
    if (matched) continue;
    if (arg == "-o") {
      if (i + 1 >= argc) return std::unexpected("missing argument after -o");
      opts.outputPath = argv[++i]; continue;
    }
    if (auto v = strip(arg, "--target=")) {
      if (auto tid = parseTargetId(*v)) { opts.targetId = *tid; continue; }
      return std::unexpected("unknown target: " + std::string(*v));
    }
    if (auto v = strip(arg, "--emit=")) {
      if (auto ek = lookup(kEmitNames, *v)) { opts.emit = *ek; opts.emitExplicit = true; continue; }
      return std::unexpected("unknown emit kind: " + std::string(*v));
    }
    if (auto v = strip(arg, "--demo=")) {
      if (auto dk = lookup(kDemoNames, *v)) { opts.demo = *dk; continue; }
      return std::unexpected("unknown demo: " + std::string(*v));
    }
    if (auto v = strip(arg, "--skip-pass=")) {
      if (auto f = lookup(kSkipFlags, *v)) { opts.skip.*(*f) = true; continue; }
      return std::unexpected("unknown pass to skip: " + std::string(*v));
    }
    if (arg.starts_with("-")) return std::unexpected("unknown option: " + std::string(arg));
    if (!opts.inputPath.empty()) return std::unexpected("multiple input files specified");
    opts.inputPath = std::string(arg);
  }
  if (!opts.emitExplicit) {
    HwTarget t = (opts.targetId == TargetId::Host) ? hostHwTarget() : hwTargetFor(opts.targetId);
    if (t.backend == BackendKind::Metal) opts.emit = EmitKind::Metal;
    else if (t.backend == BackendKind::PTX) opts.emit = EmitKind::Ptx;
  }
  if (opts.query == QueryKind::None && opts.inputPath.empty() && opts.demo == DemoKind::None)
    return std::unexpected("expected <file.uir> or --demo=<name> (try --help)");
  return opts;
}

void dumpLayoutTable(std::ostream &os, const LayoutTable &lt) {
  os << "=== Physical ADT Layouts (" << lt.target.name << ", DMP=" << (lt.target.hasDmp ? "on" : "off") << ") ===\n";
  for (const SumLayoutInfo &si : lt.sums) {
    auto ki = static_cast<size_t>(si.kind);
    os << "sum #" << si.sumId << " [" << (ki < kSumKindNames.size() ? kSumKindNames[ki] : "Tagged")
       << "] maxCell=" << si.maxCellBytes << "B untagged=" << si.untaggedCtor
       << " niches=" << si.nicheCount << " (first=" << si.firstNiche << ")\n";
    for (const CtorLayout &cl : si.ctors) {
      os << "  ctor #" << cl.ctorId << (cl.isAtom ? " [atom]" : " [cell]")
         << " size=" << cl.totalBytes << "B align=" << cl.align << " dmpPtrs=" << cl.ptrFieldCount << "\n";
      for (const FieldSlot &fs : cl.fields)
        os << "    off=" << fs.byteOffset << " sz=" << fs.byteSize << " logical=" << fs.logicalIdx
           << (fs.isDmpPtr ? " [DMP-ptr] " : " [scalar]  ") << showTy(fs.ty) << "\n";
    }
  }
}

} // namespace idr::drv
