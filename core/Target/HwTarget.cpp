// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Hardware microarchitecture descriptors for host/cross LLVM, Metal, and PTX targets.

#include "Target/HwTarget.h"

#include <array>
#include <cstddef>
#include <sstream>

namespace idr {

namespace {

constexpr std::string_view kDarwinArm64DL =
    "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";
constexpr std::string_view kX8664LinuxDL =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";
constexpr std::string_view kAarch64LinuxDL =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32";
constexpr std::string_view kNvptx64DL =
    "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-i128:128:128-"
    "f32:32:32-f64:64:64-v16:16:16-v32:32:32-v64:64:64-v128:128:128-n16:32:64";

// Fields: id, name, backend, triple, cpu, features, dataLayout,
//         page, line, vecBits, warp, sharedMem, mma(M,N,K), redZone,
//         dmp, fastBmi2, fma, unifiedMem, asyncCopy, darwin, prefer256.
constexpr std::array<HwTarget, 7> kTargets = {{
    {TargetId::Host, "apple-host", BackendKind::LLVM, "arm64-apple-macosx14.0", "apple-m1",
     "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,-ssbs", kDarwinArm64DL,
     16384, 128, 128, 1, 0, 0, 0, 0, 128, true, false, true, true, false, true, false},
    {TargetId::AppleM6, "apple-m6", BackendKind::LLVM, "arm64-apple-macosx14.0", "apple-m6",
     "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+cssc,+faminmax,+sme,+sme2", kDarwinArm64DL,
     16384, 128, 512, 1, 0, 16, 16, 16, 128, true, false, true, true, false, true, false},
    {TargetId::Zen3, "zen3", BackendKind::LLVM, "x86_64-unknown-linux-gnu", "znver3",
     "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,-avx512f", kX8664LinuxDL,
     4096, 64, 256, 1, 0, 0, 0, 0, 128, false, true, true, false, false, false, true},
    {TargetId::MetalM6, "metal-m6", BackendKind::Metal, "air64-apple-macos", "metal3.2",
     "", kDarwinArm64DL,
     16384, 128, 1024, 32, 32768, 8, 8, 8, 0, false, false, true, true, false, true, false},
    {TargetId::PtxSm86, "ptx-sm86", BackendKind::PTX, "nvptx64-nvidia-cuda", "sm_86",
     "+ptx80,+sm_86", kNvptx64DL,
     4096, 128, 1024, 32, 102400, 16, 8, 16, 0, false, false, true, false, true, false, false},
    {TargetId::Arm64Linux16K, "aarch64-linux-16k", BackendKind::LLVM, "aarch64-unknown-linux-gnu",
     "cortex-a76", "+fp-armv8,+neon,+crc,+dotprod,+lse,+rcpc", kAarch64LinuxDL,
     16384, 64, 128, 1, 0, 0, 0, 0, 0, false, false, true, false, false, false, false},
    {TargetId::Arm64Linux4K, "aarch64-linux-4k", BackendKind::LLVM, "aarch64-unknown-linux-gnu",
     "generic", "+fp-armv8,+neon", kAarch64LinuxDL,
     4096, 64, 128, 1, 0, 0, 0, 0, 0, false, false, true, false, false, false, false},
}};

struct TargetAlias { std::string_view key; TargetId id; };

constexpr std::array<TargetAlias, 18> kAliases = {{
    {"host", TargetId::Host}, {"apple-host", TargetId::Host}, {"native", TargetId::Host},
    {"arm64-apple-darwin", TargetId::Host}, {"apple-m6", TargetId::AppleM6}, {"m6", TargetId::AppleM6},
    {"zen3", TargetId::Zen3}, {"amd-zen3", TargetId::Zen3}, {"x86_64-linux", TargetId::Zen3},
    {"metal-m6", TargetId::MetalM6}, {"metal", TargetId::MetalM6},
    {"ptx-sm86", TargetId::PtxSm86}, {"ptx", TargetId::PtxSm86}, {"rtx3090", TargetId::PtxSm86},
    {"aarch64-linux-16k", TargetId::Arm64Linux16K}, {"arm64-linux-16k", TargetId::Arm64Linux16K},
    {"aarch64-linux-4k", TargetId::Arm64Linux4K}, {"arm64-linux-4k", TargetId::Arm64Linux4K},
}};

constexpr std::string_view backendName(BackendKind kind) {
  switch (kind) {
  case BackendKind::LLVM: return "llvm";
  case BackendKind::Metal: return "metal";
  case BackendKind::PTX: return "ptx";
  }
  return "llvm";
}

} // namespace

HwTarget hwTargetFor(TargetId id) {
  const auto idx = static_cast<size_t>(id);
  return idx < kTargets.size() ? kTargets[idx] : kTargets[0];
}

std::optional<TargetId> parseTargetId(std::string_view name) {
  for (const auto &a : kAliases) {
    if (a.key == name) return a.id;
  }
  return std::nullopt;
}

HwTarget hostHwTarget() {
#if defined(__APPLE__) && defined(__aarch64__)
  return hwTargetFor(TargetId::Host);
#elif defined(__x86_64__) && defined(__linux__)
  return hwTargetFor(TargetId::Zen3);
#elif defined(__aarch64__) && defined(__linux__)
  return hwTargetFor(TargetId::Arm64Linux4K);
#else
  return hwTargetFor(TargetId::Host);
#endif
}

std::string describeHwTarget(const HwTarget &t) {
  std::ostringstream os;
  os << "target: " << t.name << " (backend=" << backendName(t.backend) << ")\n"
     << "  triple: " << t.triple << ", cpu: " << t.cpu << "\n";
  if (!t.features.empty()) os << "  features: " << t.features << "\n";
  os << "  page: " << t.pageBytes << "B, cache-line: " << t.cacheLineBytes
     << "B, vector: " << t.vectorBits << "b";
  if (t.warpWidth > 1) os << ", warp: " << t.warpWidth;
  if (t.sharedMemBytes > 0) os << ", shared-mem: " << t.sharedMemBytes << "B";
  if (t.mmaM > 0) os << ", mma: " << t.mmaM << "x" << t.mmaN << "x" << t.mmaK;
  os << "\n  flags:";
  for (auto [on, lbl] : std::array<std::pair<bool, const char *>, 7>{{
           {t.hasDmp, " dmp"}, {t.hasFastBmi2, " fast-bmi2"}, {t.hasFma, " fma"},
           {t.hasUnifiedMemory, " unified-mem"}, {t.hasAsyncCopy, " async-copy"},
           {t.isDarwin, " darwin"}, {t.prefer256BitVec, " prefer-256b-vec"}}})
    if (on) os << lbl;
  os << "\n";
  return os.str();
}

} // namespace idr
