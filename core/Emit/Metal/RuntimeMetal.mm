// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Live Apple Metal GPU execution bridge using MTLResourceStorageModeShared
// zero-copy unified memory on Apple Silicon Macs.

#include "RuntimeMetal.h"

#ifdef __APPLE__

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <chrono>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

namespace idr {
namespace {

// Owning RAII handle for Cocoa/Metal +1 objects safe under both MRR and ARC.
template <class T>
struct ObjcPtr {
  T ptr = nil;
  ObjcPtr() = default;
  explicit ObjcPtr(T p) : ptr(p) {}
  ~ObjcPtr() { reset(); }
  ObjcPtr(const ObjcPtr &) = delete;
  ObjcPtr &operator=(const ObjcPtr &) = delete;
  ObjcPtr(ObjcPtr &&o) noexcept : ptr(o.ptr) { o.ptr = nil; }
  ObjcPtr &operator=(ObjcPtr &&o) noexcept {
    if (this != &o) { reset(); ptr = o.ptr; o.ptr = nil; }
    return *this;
  }
  void reset() {
#if !__has_feature(objc_arc)
    if (ptr != nil) [ptr release];
#endif
    ptr = nil;
  }
  T get() const { return ptr; }
  explicit operator bool() const { return ptr != nil; }
};

struct CopyBack { id<MTLBuffer> buf = nil; void *hostPtr = nullptr; size_t numBytes = 0; };

ObjcPtr<NSString *> toNSString(std::string_view s) {
  return ObjcPtr<NSString *>([[NSString alloc] initWithBytes:s.data() length:s.size() encoding:NSUTF8StringEncoding]);
}
MTLSize mtlSize(uint32_t x, uint32_t y, uint32_t z) {
  return MTLSizeMake(static_cast<NSUInteger>(x), static_cast<NSUInteger>(y), static_cast<NSUInteger>(z));
}
double elapsedMs(std::chrono::steady_clock::time_point t0) {
  return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
}
std::string nsErrStr(NSError *err, std::string_view fallback) {
  NSString *desc = (err != nil) ? [err localizedDescription] : nil;
  const char *u = (desc != nil) ? [desc UTF8String] : nullptr;
  return u ? std::string(u) : std::string(fallback);
}

} // namespace

bool isMetalAvailable() {
  @autoreleasepool { return static_cast<bool>(ObjcPtr<id<MTLDevice>>(MTLCreateSystemDefaultDevice())); }
}

Result<MetalRunMetrics> runMetalKernel(std::string_view mslSource, std::string_view kernelName,
                                       std::span<const MetalBufferArg> args,
                                       uint32_t gridX, uint32_t gridY, uint32_t gridZ,
                                       uint32_t tgX, uint32_t tgY, uint32_t tgZ) {
  if (!gridX || !gridY || !gridZ || !tgX || !tgY || !tgZ)
    return std::unexpected("Metal dispatch geometry must be strictly positive");

  @autoreleasepool {
    ObjcPtr<id<MTLDevice>> dev(MTLCreateSystemDefaultDevice());
    if (!dev) return std::unexpected("no Apple Metal GPU device available");

    const auto tComp0 = std::chrono::steady_clock::now();
    auto srcStr = toNSString(mslSource);
    if (!srcStr) return std::unexpected("failed to decode MSL source as UTF-8");

    ObjcPtr<MTLCompileOptions *> opts([[MTLCompileOptions alloc] init]);
    if (@available(macOS 15.0, *)) opts.get().languageVersion = MTLLanguageVersion3_2;
    else if (@available(macOS 14.0, *)) opts.get().languageVersion = MTLLanguageVersion3_1;
    else opts.get().languageVersion = MTLLanguageVersion3_0;

    NSError *err = nil;
    ObjcPtr<id<MTLLibrary>> lib([dev.get() newLibraryWithSource:srcStr.get() options:opts.get() error:&err]);
    if (!lib) return std::unexpected("Metal MSL compilation failed: " + nsErrStr(err, "unknown compiler error"));

    auto fnStr = toNSString(kernelName);
    ObjcPtr<id<MTLFunction>> fn(fnStr ? [lib.get() newFunctionWithName:fnStr.get()] : nil);
    if (!fn) return std::unexpected("Metal kernel '" + std::string(kernelName) + "' not found");

    err = nil;
    ObjcPtr<id<MTLComputePipelineState>> pso([dev.get() newComputePipelineStateWithFunction:fn.get() error:&err]);
    if (!pso) return std::unexpected("Metal pipeline creation failed: " + nsErrStr(err, "unknown pipeline error"));
    const double compileMs = elapsedMs(tComp0);

    const uint64_t tgTotal = static_cast<uint64_t>(tgX) * tgY * tgZ;
    const uint64_t maxTg = static_cast<uint64_t>([pso.get() maxTotalThreadsPerThreadgroup]);
    if (tgTotal > maxTg)
      return std::unexpected("Metal threadgroup size " + std::to_string(tgTotal) + " exceeds device max " + std::to_string(maxTg));

    ObjcPtr<id<MTLCommandQueue>> queue([dev.get() newCommandQueue]);
    id<MTLCommandBuffer> cmdBuf = queue ? [queue.get() commandBuffer] : nil;
    id<MTLComputeCommandEncoder> enc = (cmdBuf != nil) ? [cmdBuf computeCommandEncoder] : nil;
    if (enc == nil) return std::unexpected("failed to create Metal compute encoder");

    [enc setComputePipelineState:pso.get()];
    std::vector<ObjcPtr<id<MTLBuffer>>> ownedBufs;
    ownedBufs.reserve(args.size());
    std::vector<CopyBack> copyBacks;
    constexpr uintptr_t kPageBytes = 16384u;

    for (size_t i = 0; i < args.size(); ++i) {
      const MetalBufferArg &arg = args[i];
      const auto idx = static_cast<NSUInteger>(i);
      if (arg.isScalar) {
        const size_t nb = arg.scalarBytes > 0u ? static_cast<size_t>(arg.scalarBytes) : sizeof(uint64_t);
        [enc setBytes:&arg.scalarBits length:static_cast<NSUInteger>(nb) atIndex:idx];
        continue;
      }
      if (!arg.hostPtr || arg.numBytes == 0u) {
        [enc endEncoding];
        return std::unexpected("Metal buffer arg " + std::to_string(i) + " is null or empty");
      }
      ObjcPtr<id<MTLBuffer>> buf;
      const auto len = static_cast<NSUInteger>(arg.numBytes);
      if ((reinterpret_cast<uintptr_t>(arg.hostPtr) % kPageBytes == 0u) && (arg.numBytes % kPageBytes == 0u)) {
        buf = ObjcPtr<id<MTLBuffer>>([dev.get() newBufferWithBytesNoCopy:arg.hostPtr length:len
                                                                 options:MTLResourceStorageModeShared deallocator:nil]);
      }
      if (!buf) {
        buf = ObjcPtr<id<MTLBuffer>>([dev.get() newBufferWithLength:len options:MTLResourceStorageModeShared]);
        if (!buf) { [enc endEncoding]; return std::unexpected("Metal buffer allocation failed"); }
        std::memcpy([buf.get() contents], arg.hostPtr, arg.numBytes);
        copyBacks.push_back({buf.get(), arg.hostPtr, arg.numBytes});
      }
      [enc setBuffer:buf.get() offset:0u atIndex:idx];
      ownedBufs.push_back(std::move(buf));
    }

    const MTLSize tgSz = mtlSize(tgX, tgY, tgZ);
    if ([dev.get() supportsFamily:MTLGPUFamilyApple4]) [enc dispatchThreads:mtlSize(gridX, gridY, gridZ) threadsPerThreadgroup:tgSz];
    else [enc dispatchThreadgroups:mtlSize((gridX + tgX - 1u) / tgX, (gridY + tgY - 1u) / tgY, (gridZ + tgZ - 1u) / tgZ)
             threadsPerThreadgroup:tgSz];
    [enc endEncoding];

    const auto tExec0 = std::chrono::steady_clock::now();
    [cmdBuf commit];
    [cmdBuf waitUntilCompleted];
    const double wallMs = elapsedMs(tExec0);
    if ([cmdBuf error] != nil)
      return std::unexpected("Metal kernel execution failed: " + nsErrStr([cmdBuf error], "GPU command buffer error"));
    for (const CopyBack &cb : copyBacks) std::memcpy(cb.hostPtr, [cb.buf contents], cb.numBytes);

    const double gpu0 = [cmdBuf GPUStartTime], gpu1 = [cmdBuf GPUEndTime];
    NSString *dnm = [dev.get() name];
    return MetalRunMetrics{
        compileMs, (gpu1 > gpu0) ? ((gpu1 - gpu0) * 1000.0) : wallMs,
        (dnm != nil && [dnm UTF8String] != nullptr) ? std::string([dnm UTF8String]) : std::string("Apple Metal GPU"),
        [dev.get() hasUnifiedMemory] == YES};
  }
}

} // namespace idr

#else

namespace idr {
bool isMetalAvailable() { return false; }
Result<MetalRunMetrics> runMetalKernel(std::string_view, std::string_view, std::span<const MetalBufferArg>,
                                       uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t) {
  return std::unexpected("Apple Metal runtime is only available on macOS");
}
} // namespace idr

#endif
