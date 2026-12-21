// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The source application emits complete backing stores. Bind each allocation
// once, including a tied transpose, and keep it alive through completion.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <mach/mach.h>
#include <algorithm>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <string_view>
#include <vector>
#ifdef ARRAY_ENTRY
#include <memory>
#include "rust/shard/Pull.h"
#endif

using Clock = std::chrono::steady_clock;
using Samples = std::vector<double>;

static double elapsed(Clock::time_point start) {
  return std::chrono::duration<double, std::micro>(Clock::now() - start).count();
}

static uint64_t footprint() {
  task_vm_info_data_t info{};
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&info, &count) != KERN_SUCCESS)
    return 0;
  return info.phys_footprint;
}

static void report(const char *name, Samples &us) {
  double first = us.front();
  std::sort(us.begin() + 1, us.end());
  size_t warm = us.size() - 1;
  printf(" %s_first_us=%.3f %s_p50_us=%.3f %s_p95_us=%.3f", name, first, name,
         us[(warm + 1) / 2], name, us[(warm * 95 + 99) / 100]);
}

template<class T>
static T readAt(const void *bytes, size_t i) {
  T value;
  std::memcpy(&value, static_cast<const uint8_t *>(bytes) + i * sizeof(T), sizeof(T));
  return value;
}

// At publication the compiler checked the source vectors. Establish the
// indirect bounds on the bytes the worker actually borrows after loading.
static bool validIndices(NSString *role, NSData *storage, NSDictionary *op) {
  bool offsets = [role isEqual:@"offsets"];
  if (!offsets && ![role isEqual:@"indices"]) return true;
  NSUInteger entries = [op[@"entries"] unsignedIntegerValue];
  NSUInteger count = offsets ? [op[@"m"] unsignedIntegerValue] + 1 : entries;
  NSUInteger limit = offsets ? entries : [op[@"samples"] unsignedIntegerValue];
  if (storage.length % 8 || storage.length / 8 != count) return false;
  uint64_t previous = 0;
  for (NSUInteger i = 0; i < count; ++i) {
    auto x = readAt<uint64_t>(storage.bytes, i);
    if (offsets ? ((!i && x) || x < previous || x > limit) : x >= limit) return false;
    previous = x;
  }
  return !offsets || previous == entries;
}

#ifdef ARRAY_ENTRY
extern "C" void ARRAY_ENTRY(void **, int64_t begin, int64_t end);
#else
static MTLSize sizeOf(NSArray<NSNumber *> *a) {
  return MTLSizeMake(a[0].unsignedIntegerValue, a[1].unsignedIntegerValue, a[2].unsignedIntegerValue);
}
#endif

int main(int argc, char **argv) {
  @autoreleasepool {
    auto positive = [](std::string_view s, auto &value) {
      auto end = s.data() + s.size();
      auto [p, error] = std::from_chars(s.data(), end, value);
      return error == std::errc{} && p == end && value > 0;
    };
    unsigned long iterations;
    if (argc < 2 || !positive(argv[1], iterations) || iterations < 2) return 2;
#ifdef ARRAY_ENTRY
    uint32_t width;
    if ((argc != 3 && argc != 4) || !std::string_view(argv[2]).starts_with("--workers=") ||
        !positive(argv[2] + 10, width)) return 2;
#else
    if (argc != 2) return 2;
#endif
    const auto start = Clock::now();
    size_t complete = 0;
    auto fail = [&](NSString *reason) {
      fprintf(stderr, "completed=%zu/%lu error=%s\n", complete, iterations, reason.UTF8String);
      return 1;
    };
    NSError *error = nil;
    NSData *raw = [NSData dataWithContentsOfFile:@"plan.json"];
    if (!raw) return fail(@"missing plan.json");
    NSDictionary *plan = [NSJSONSerialization JSONObjectWithData:raw options:0 error:&error];
    if (!plan) return fail(error.localizedDescription);
    NSDictionary *op = plan[@"operation"];
    NSArray *bindings = op[@"bindings"];
#ifdef ARRAY_ENTRY
    if (![op[@"target"] isEqual:@"cpu"]) return fail(@"expected a CPU product");
#else
    if (![op[@"target"] isEqual:@"metal"]) return fail(@"expected a Metal product");
    // An empty launch has a manifest only. It publishes no backing files.
    if ([plan[@"empty"] boolValue]) {
      for (NSDictionary *b in bindings)
        if ([b[@"role"] isEqual:@"output"] && [b[@"backingBytes"] unsignedIntegerValue])
          return fail(@"empty grid has a nonempty result");
      puts("empty result, no GPU submission");
      return 0;
    }
#endif
    NSMutableDictionary *allocs = [NSMutableDictionary dictionary];
    // The CPU argument table borrows raw bytes through the last join and
    // result read. ARC must retain the backing allocations for this scope.
    __attribute__((objc_precise_lifetime)) NSMutableArray<NSMutableData *> *buffers =
        [NSMutableArray array];
    struct Output { NSUInteger slot, bytes; };
    std::vector<Output> results;
    NSUInteger resultBytes = 0, backingBytes = 0;
    for (NSDictionary *b in bindings) {
      const NSUInteger bytes = [b[@"backingBytes"] unsignedIntegerValue];
      const BOOL output = [b[@"role"] isEqual:@"output"];
      NSNumber *key = b[@"backingId"];
      NSMutableData *storage = output ? nil : allocs[key];
      if (!storage) {
        if (output) {
          results.push_back({buffers.count, bytes});
          resultBytes += bytes;
          storage = [NSMutableData dataWithLength:bytes];
        } else {
          NSString *file = [key.stringValue stringByAppendingString:@".bin"];
          storage = [NSMutableData dataWithContentsOfFile:file];
          if (!storage) return fail(file);
          allocs[key] = storage;
        }
        backingBytes += bytes;
      }
      if (!storage || storage.length != bytes || !validIndices(b[@"role"], storage, op[@"op"]))
        return fail(b[@"slot"]);
      [buffers addObject:storage];
    }
    if (results.empty()) return fail(@"expected a fresh output");
    // Bind a real address even for a zero-length read inside a nonempty launch.
    for (NSMutableData *b in buffers) if (!b.length) b.length = sizeof(float);
    for (NSNumber *scalar in plan[@"args"]) {
      int64_t value = scalar.longLongValue;
      if (value != [op[@"op"][@"m"] longLongValue]) return fail(@"inconsistent row extent");
      [buffers addObject:[NSMutableData dataWithBytes:&value length:sizeof(value)]];
    }
    NSArray<NSNumber *> *alignment = plan[@"alignBytes"];
    if (alignment.count != buffers.count) return fail(@"incomplete binding layout");
    auto aligned = [&](NSUInteger slot, uint64_t base) {
      auto bytes = alignment[slot].unsignedIntegerValue;
      return base && bytes && base % bytes == 0;
    };
    Samples wall, gpu;
    wall.reserve(iterations);
    gpu.reserve(iterations);
#ifdef ARRAY_ENTRY
    std::vector<void *> args;
    for (NSMutableData *b in buffers) {
      void *base = b.mutableBytes;
      if (!aligned(args.size(), reinterpret_cast<uintptr_t>(base))) return fail(@"CPU binding alignment");
      args.push_back(base);
    }
    const int64_t rows = [op[@"op"][@"m"] longLongValue];
    int64_t span = std::max<int64_t>(1, rows);
    if (argc == 4 && !positive(argv[3], span)) return 2;
    IdrisRtRowPlan rowPlan{};
    if (!idris_rt_shard_prepare_rows(&rowPlan, rows, span, ARRAY_ENTRY))
      return fail(@"invalid CPU row plan");
    auto closePool = [](IdrisRtShardRuntime *rt) { idris_rt_shard_shutdown(rt, nullptr, nullptr); };
    IdrisRtShardRequest request{width, width, 0, 0};
    IdrisRtShardAdmission grant{};
    std::unique_ptr<IdrisRtShardRuntime, decltype(closePool)> pool(idris_rt_shard_admit(&request, nullptr, &grant));
    if (!pool) return fail([NSString stringWithFormat:@"CPU width %u refused (%u)", width, grant.refusal]);
    printf("workers=%u row_span=%lld ", grant.admitted, span);
#else
    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) return fail(@"no Metal device");
    MTLCompileOptions *options = [MTLCompileOptions new];
    options.languageVersion = MTLLanguageVersion3_2;
    options.mathMode = MTLMathModeSafe;
    options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    NSString *source = [NSString stringWithContentsOfFile:@"kernel.metal" encoding:NSUTF8StringEncoding error:&error];
    if (!source) return fail(error.localizedDescription);
    id<MTLLibrary> lib = [device newLibraryWithSource:source options:options error:&error];
    if (!lib) return fail(error.localizedDescription);
    id<MTLFunction> fn = [lib newFunctionWithName:op[@"planName"]];
    if (!fn) return fail(@"missing kernel entry");
    id<MTLComputePipelineState> pipeline = [device newComputePipelineStateWithFunction:fn error:&error];
    if (!pipeline) return fail(error.localizedDescription);
    if (pipeline.threadExecutionWidth != [plan[@"simdWidth"] unsignedIntegerValue])
      return fail(@"Metal SIMD width differs from the compiled schedule");
    id<MTLCommandQueue> queue = [device newCommandQueue];
    if (!queue) return fail(@"cannot create command queue");
    MTLSize grid = sizeOf(plan[@"grid"]), block = sizeOf(plan[@"block"]), limit = device.maxThreadsPerThreadgroup;
    if (!grid.width || !grid.height || !grid.depth || !block.width || !block.height || !block.depth ||
        block.width > limit.width || block.height > limit.height || block.depth > limit.depth ||
        block.width * block.height * block.depth > pipeline.maxTotalThreadsPerThreadgroup ||
        pipeline.staticThreadgroupMemoryLength > device.maxThreadgroupMemoryLength)
      return fail(@"launch exceeds device or pipeline capabilities");
    NSMapTable *bound = [NSMapTable mapTableWithKeyOptions:NSPointerFunctionsObjectPointerPersonality
                                             valueOptions:NSPointerFunctionsStrongMemory];
    NSMutableArray<id<MTLBuffer>> *slots = [NSMutableArray array];
    for (NSMutableData *b in buffers) {
      id<MTLBuffer> buf = [bound objectForKey:b];
      if (!buf) {
        buf = [device newBufferWithBytes:b.bytes length:b.length options:MTLResourceStorageModeShared];
        if (!buf) return fail(@"Metal allocation failed");
        [bound setObject:buf forKey:b];
      }
      if (buf.length != b.length || !aligned(slots.count, buf.gpuAddress)) return fail(@"Metal binding layout");
      [slots addObject:buf];
    }
    printf("device=%s simd_width=%lu scratch_bytes=%lu ", device.name.UTF8String,
           pipeline.threadExecutionWidth, pipeline.staticThreadgroupMemoryLength);
#endif
    const double setup = elapsed(start);
    for (; complete < iterations; ++complete) @autoreleasepool {
      const auto submit = Clock::now();
#ifdef ARRAY_ENTRY
      if (!idris_rt_shard_run_rows(pool.get(), &rowPlan, args.data()))
        return fail(@"CPU row dispatch failed");
      wall.push_back(elapsed(submit));
#else
      id<MTLCommandBuffer> cb = [queue commandBuffer];
      id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
      if (!enc) return fail(@"cannot encode");
      [enc setComputePipelineState:pipeline];
      for (NSUInteger i = 0; i < slots.count; ++i) [enc setBuffer:slots[i] offset:0 atIndex:i];
      [enc dispatchThreadgroups:grid threadsPerThreadgroup:block];
      [enc endEncoding];
      [cb commit];
      [cb waitUntilCompleted];
      wall.push_back(elapsed(submit));
      if (cb.status != MTLCommandBufferStatusCompleted) return fail(cb.error.localizedDescription);
      gpu.push_back((cb.GPUEndTime - cb.GPUStartTime) * 1e6);
#endif
    }
    printf("completed=%zu/%lu setup_us=%.3f backing_bytes=%lu footprint_bytes=%llu outputs=%lu",
           complete, iterations, setup, backingBytes, footprint(), resultBytes / sizeof(float));
    for (auto [slot, bytes] : results) {
#ifdef ARRAY_ENTRY
      const void *values = args[slot];
#else
      const void *values = slots[slot].contents;
#endif
      double sum = 0;
      for (NSUInteger i = 0; i < bytes / sizeof(float); ++i) sum += readAt<float>(values, i);
      printf(" %s_sum=%.17g", [bindings[slot][@"slot"] UTF8String], sum);
    }
    report("host", wall);
    if (!gpu.empty()) report("gpu", gpu);
    puts("");
    return 0;
  }
}
