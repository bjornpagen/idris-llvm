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
class ObjcPtr {
public:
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

private:
  T ptr = nil;
};

struct CopyBack {
  id<MTLBuffer> buf = nil;
  void *hostPtr = nullptr;
  size_t numBytes = 0;
};

std::string nsErrStr(NSError *err, std::string_view fallback) {
  if (err == nil) return std::string(fallback);
  NSString *desc = [err localizedDescription];
  const char *u = (desc != nil) ? [desc UTF8String] : nullptr;
  return u != nullptr ? std::string(u) : std::string(fallback);
}

} // namespace

bool isMetalAvailable() {
  @autoreleasepool {
    ObjcPtr<id<MTLDevice>> dev(MTLCreateSystemDefaultDevice());
    return static_cast<bool>(dev);
  }
}

Result<MetalRunMetrics> runMetalKernel(std::string_view mslSource,
                                       std::string_view kernelName,
                                       std::span<const MetalBufferArg> args,
                                       uint32_t gridX, uint32_t gridY, uint32_t gridZ,
                                       uint32_t tgX, uint32_t tgY, uint32_t tgZ) {
  if (gridX == 0u || gridY == 0u || gridZ == 0u || tgX == 0u || tgY == 0u || tgZ == 0u) {
    return std::unexpected("Metal dispatch geometry must be strictly positive");
  }

  @autoreleasepool {
    ObjcPtr<id<MTLDevice>> dev(MTLCreateSystemDefaultDevice());
    if (!dev) return std::unexpected("no Apple Metal GPU device available");

    const auto tComp0 = std::chrono::steady_clock::now();
    ObjcPtr<NSString *> srcStr([[NSString alloc]
        initWithBytes:mslSource.data() length:mslSource.size() encoding:NSUTF8StringEncoding]);
    if (!srcStr) return std::unexpected("failed to decode MSL source as UTF-8");

    ObjcPtr<MTLCompileOptions *> opts([[MTLCompileOptions alloc] init]);
    if (@available(macOS 15.0, *)) {
      opts.get().languageVersion = MTLLanguageVersion3_2;
    } else if (@available(macOS 14.0, *)) {
      opts.get().languageVersion = MTLLanguageVersion3_1;
    } else {
      opts.get().languageVersion = MTLLanguageVersion3_0;
    }

    NSError *err = nil;
    ObjcPtr<id<MTLLibrary>> lib(
        [dev.get() newLibraryWithSource:srcStr.get() options:opts.get() error:&err]);
    if (!lib) {
      return std::unexpected("Metal MSL compilation failed: " +
                             nsErrStr(err, "unknown compiler error"));
    }

    ObjcPtr<NSString *> fnStr([[NSString alloc]
        initWithBytes:kernelName.data() length:kernelName.size() encoding:NSUTF8StringEncoding]);
    ObjcPtr<id<MTLFunction>> fn(fnStr ? [lib.get() newFunctionWithName:fnStr.get()] : nil);
    if (!fn) {
      return std::unexpected("Metal kernel '" + std::string(kernelName) + "' not found");
    }

    err = nil;
    ObjcPtr<id<MTLComputePipelineState>> pso(
        [dev.get() newComputePipelineStateWithFunction:fn.get() error:&err]);
    if (!pso) {
      return std::unexpected("Metal pipeline creation failed: " +
                             nsErrStr(err, "unknown pipeline error"));
    }
    const double compileMs = std::chrono::duration<double, std::milli>(
                                 std::chrono::steady_clock::now() - tComp0)
                                 .count();

    const uint64_t tgTotal = static_cast<uint64_t>(tgX) * tgY * tgZ;
    const uint64_t maxTg = static_cast<uint64_t>([pso.get() maxTotalThreadsPerThreadgroup]);
    if (tgTotal > maxTg) {
      return std::unexpected("Metal threadgroup size " + std::to_string(tgTotal) +
                             " exceeds device max " + std::to_string(maxTg));
    }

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
      const NSUInteger idx = static_cast<NSUInteger>(i);
      if (arg.isScalar) {
        const size_t nb = arg.scalarBytes > 0u ? static_cast<size_t>(arg.scalarBytes)
                                               : sizeof(uint64_t);
        [enc setBytes:&arg.scalarBits length:static_cast<NSUInteger>(nb) atIndex:idx];
        continue;
      }
      if (arg.hostPtr == nullptr || arg.numBytes == 0u) {
        [enc endEncoding];
        return std::unexpected("Metal buffer arg " + std::to_string(i) + " is null or empty");
      }
      const uintptr_t addr = reinterpret_cast<uintptr_t>(arg.hostPtr);
      ObjcPtr<id<MTLBuffer>> buf;
      bool zeroCopy = false;
      if ((addr % kPageBytes == 0u) && (arg.numBytes % kPageBytes == 0u)) {
        buf = ObjcPtr<id<MTLBuffer>>([dev.get()
            newBufferWithBytesNoCopy:arg.hostPtr
                              length:static_cast<NSUInteger>(arg.numBytes)
                             options:MTLResourceStorageModeShared
                         deallocator:nil]);
        zeroCopy = static_cast<bool>(buf);
      }
      if (!zeroCopy) {
        buf = ObjcPtr<id<MTLBuffer>>([dev.get()
            newBufferWithLength:static_cast<NSUInteger>(arg.numBytes)
                        options:MTLResourceStorageModeShared]);
        if (!buf) {
          [enc endEncoding];
          return std::unexpected("Metal buffer allocation failed");
        }
        std::memcpy([buf.get() contents], arg.hostPtr, arg.numBytes);
        copyBacks.push_back(CopyBack{buf.get(), arg.hostPtr, arg.numBytes});
      }
      [enc setBuffer:buf.get() offset:0u atIndex:idx];
      ownedBufs.push_back(std::move(buf));
    }

    const MTLSize tgSz = MTLSizeMake(static_cast<NSUInteger>(tgX),
                                     static_cast<NSUInteger>(tgY),
                                     static_cast<NSUInteger>(tgZ));
    if ([dev.get() supportsFamily:MTLGPUFamilyApple4]) {
      [enc dispatchThreads:MTLSizeMake(static_cast<NSUInteger>(gridX),
                                       static_cast<NSUInteger>(gridY),
                                       static_cast<NSUInteger>(gridZ))
          threadsPerThreadgroup:tgSz];
    } else {
      [enc dispatchThreadgroups:MTLSizeMake(static_cast<NSUInteger>((gridX + tgX - 1u) / tgX),
                                            static_cast<NSUInteger>((gridY + tgY - 1u) / tgY),
                                            static_cast<NSUInteger>((gridZ + tgZ - 1u) / tgZ))
          threadsPerThreadgroup:tgSz];
    }
    [enc endEncoding];

    const auto tExec0 = std::chrono::steady_clock::now();
    [cmdBuf commit];
    [cmdBuf waitUntilCompleted];
    const double wallMs = std::chrono::duration<double, std::milli>(
                              std::chrono::steady_clock::now() - tExec0)
                              .count();
    if ([cmdBuf error] != nil) {
      return std::unexpected("Metal kernel execution failed: " +
                             nsErrStr([cmdBuf error], "GPU command buffer error"));
    }
    for (const CopyBack &cb : copyBacks) {
      std::memcpy(cb.hostPtr, [cb.buf contents], cb.numBytes);
    }

    const double gpu0 = [cmdBuf GPUStartTime], gpu1 = [cmdBuf GPUEndTime];
    NSString *dnm = [dev.get() name];
    MetalRunMetrics m;
    m.compileMs = compileMs;
    m.gpuExecMs = (gpu1 > gpu0) ? ((gpu1 - gpu0) * 1000.0) : wallMs;
    m.deviceName = (dnm != nil && [dnm UTF8String] != nullptr) ? std::string([dnm UTF8String])
                                                               : std::string("Apple Metal GPU");
    m.unifiedMemory = ([dev.get() hasUnifiedMemory] == YES);
    return m;
  }
}

} // namespace idr

#else

namespace idr {

bool isMetalAvailable() { return false; }

Result<MetalRunMetrics> runMetalKernel(std::string_view, std::string_view,
                                       std::span<const MetalBufferArg>, uint32_t, uint32_t,
                                       uint32_t, uint32_t, uint32_t, uint32_t) {
  return std::unexpected("Apple Metal runtime is only available on macOS");
}

} // namespace idr

#endif
